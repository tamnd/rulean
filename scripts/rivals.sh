#!/usr/bin/env bash
# Runs rulean and the rival kernels on one export with one thread, and prints one line for each kernel (spec perf/18).
#
# Usage: scripts/rivals.sh EXPORT KERNEL...
#
# The output line is "kernel exit instructions wall_s maxrss_bytes". The counts come from /usr/bin/time -l on macOS. The kernels are rulean, rulean-R, nanoda, sokonanoda, kefir, con-ron, nano-lean, gruszka and official. Set RIVALS_BIN to the directory of the rival binaries, RULEAN to the rulean binary, LEANCHECKER to the official checker and TO to the time limit in seconds (1800 by default). The script writes its temporary files in a new directory and removes them at the end.

set -uo pipefail

if [ "$#" -lt 2 ]; then
  echo "usage: $0 EXPORT KERNEL..." >&2
  exit 64
fi
in="$1"
shift
here="$(cd "$(dirname "$0")/.." && pwd)"
bin="${RIVALS_BIN:-$here/_tmp/rivals/bin}"
rulean="${RULEAN:-$here/target/release/rulean}"
leanchecker="${LEANCHECKER:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker}"
limit="${TO:-1800}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cd "$work" || exit 1
cat > nanoda.json <<'J'
{"use_stdin": true, "nat_extension": true, "string_extension": true, "unpermitted_axiom_hard_error": false, "unsafe_permit_all_axioms": true, "num_threads": 1, "stack_size_bytes": 268435456}
J

# one NAME STDIN CMD...: runs CMD with a time limit, with STDIN as the standard input if it is not empty.
one() {
  local name="$1" stdin="$2"
  shift 2
  if [ -n "$stdin" ]; then
    /usr/bin/time -l -o time.txt perl -e 'alarm shift; exec @ARGV or die' "$limit" "$@" < "$stdin" > /dev/null 2>&1
  else
    /usr/bin/time -l -o time.txt perl -e 'alarm shift; exec @ARGV or die' "$limit" "$@" > /dev/null 2>&1
  fi
  local code=$?
  local ins wall rss
  ins="$(awk '/instructions retired/ {print $1}' time.txt)"
  wall="$(awk '/ real / {print $1; exit}' time.txt)"
  rss="$(awk '/maximum resident/ {print $1}' time.txt)"
  echo "$name $code ${ins:-0} ${wall:-0} ${rss:-0}"
}

for k in "$@"; do
  case "$k" in
    rulean) one rulean "" "$rulean" check --threads 1 --report /dev/null "$in" ;;
    rulean-R) one rulean-R "" "$rulean" check --threads 1 --engine R --report /dev/null "$in" ;;
    nanoda) one nanoda "$in" "$bin/nanoda" nanoda.json ;;
    sokonanoda) one sokonanoda "$in" "$bin/sokonanoda" --stdin --nat-extension --string-extension --axiom-allow-all --threads 1 ;;
    kefir) IN="$in" one kefir "" "$bin/kefir" --axiom-policy=allow-all-declared-axioms ;;
    con-ron) one con-ron "" "$bin/con-ron" --verified --jobs=1 "$in" ;;
    nano-lean) one nano-lean "" "$bin/nl-fast" -q -j 1 --no-cache "$in" ;;
    gruszka)
      # gruszka reads a packed file, so the count is the sum of the pack and the check.
      a="$(one susz "" "$bin/susz" pack --no-index "$in" "$work/pack.gz")"
      b="$(one gruszka "" "$bin/gruszka" "$work/pack.gz" 1)"
      echo "$a $b" | awk '{print "gruszka", ($2 != 0 ? $2 : $7), $3 + $8, $4 + $9, ($5 > $10 ? $5 : $10)}'
      ;;
    official) one official "" "$leanchecker" --from-export "$in" ;;
    *) echo "unknown kernel: $k" >&2 ;;
  esac
done
