#!/usr/bin/env bash
# Builds target/release/rulean with profile-guided optimization (spec perf/19.18).
#
# Usage: scripts/pgo-build.sh [--profile FILE]
#
# The script builds an instrumented rulean, checks each export of the training set with it, merges the counts into one profile, and builds rulean again with that profile. With `--profile FILE`, the script writes the merged profile to FILE and does not do the last build. The release workflow uses this mode, so that the two builders of a target use the same profile and get the same binary.
#
# The training set is the test tarball of the Lean Kernel Arena, the same download as scripts/arena-fetch.sh. Set RULEAN_PGO_TESTS to a directory of exports to use it in place of the download. Set RULEAN_PGO_TRAIN to more exports, separated by spaces.
#
# The script keeps RUSTFLAGS and CARGO_TARGET_DIR of the caller. The instrumented build goes to a separate directory, so it does not replace the normal build.

set -euo pipefail
cd "$(dirname "$0")/.."

profile_out=""
if [ "$#" -eq 2 ] && [ "$1" = "--profile" ]; then
  profile_out="$2"
elif [ "$#" -ne 0 ]; then
  echo "usage: $0 [--profile FILE]" >&2
  exit 64
fi

url="https://arena.lean-lang.org/lean-arena-tests.tar.gz"
target_dir="${CARGO_TARGET_DIR:-target}"
work="$target_dir/pgo"
rm -rf "$work"
mkdir -p "$work/raw"

# rustc on Windows reads native paths. Git Bash gives paths of the form /d/a, so the script converts each path that it gives to rustc.
native() {
  if command -v cygpath >/dev/null; then cygpath -m "$1"; else echo "$1"; fi
}
abs() {
  (cd "$(dirname "$1")" && echo "$(pwd -P)/$(basename "$1")")
}

host="$(rustc -vV | sed -n 's/^host: //p')"
profdata="$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata"
if [ ! -x "$profdata" ] && [ ! -x "$profdata.exe" ]; then
  rustup component add llvm-tools >/dev/null
fi
if [ ! -x "$profdata" ] && [ ! -x "$profdata.exe" ]; then
  profdata="llvm-profdata"
fi

tests="${RULEAN_PGO_TESTS:-}"
if [ -z "$tests" ]; then
  tests="$work/tests"
  mkdir -p "$tests"
  curl -sSfL --retry 3 -o "$work/tests.tar.gz" "$url"
  tar -xzf "$work/tests.tar.gz" -C "$tests"
fi

ext=""
case "$host" in *windows*) ext=".exe" ;; esac
raw="$(native "$(abs "$work/raw")")"
base_flags="${RUSTFLAGS:-}"

RUSTFLAGS="$base_flags -Cprofile-generate=$raw" CARGO_TARGET_DIR="$work/build" cargo build --release --locked --bin rulean
bin="$work/build/release/rulean$ext"

count=0
while IFS= read -r -d '' file; do
  "$bin" check --profile v4.35 --threads 1 "$file" >/dev/null 2>&1 || true
  count=$((count + 1))
done < <(find "$tests" -name '*.ndjson' -print0 | sort -z)
for file in ${RULEAN_PGO_TRAIN:-}; do
  "$bin" check --profile v4.35 --threads 1 "$file" >/dev/null 2>&1 || true
  count=$((count + 1))
done
if [ "$count" -eq 0 ]; then
  echo "$0: the training set has no export" >&2
  exit 1
fi

merged="$work/rulean.profdata"
"$profdata" merge -o "$merged" "$work/raw"
echo "$0: the profile of $count exports is in $merged"

if [ -n "$profile_out" ]; then
  mkdir -p "$(dirname "$profile_out")"
  cp "$merged" "$profile_out"
  exit 0
fi

RUSTFLAGS="$base_flags -Cprofile-use=$(native "$(abs "$merged")")" cargo build --release --locked --bin rulean
