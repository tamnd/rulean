#!/usr/bin/env bash
# Builds target/release/rulean with profile-guided optimization (spec perf/19.18).
#
# Usage: scripts/pgo-build.sh [--profile FILE]
#
# The script builds an instrumented rulean, checks each export of the training set with it, merges the counts into one profile, and builds rulean again with that profile. With `--profile FILE`, the script writes the merged profile to FILE and does not do the last build. The release workflow uses this mode, so that the two builders of a target use the same profile and get the same binary.
#
# The training set is the test tarball of the Lean Kernel Arena, the same download as scripts/arena-fetch.sh. Set RULEAN_PGO_TESTS to a directory of exports to use it in place of the download. Set RULEAN_PGO_TRAIN to more exports, separated by spaces.
#
# On Linux, the training set also has the export of `init` (spec perf/19.36). The script downloads the release of Lean 4.36.0, checks its digest, makes the export with `leanexport Init`, and checks the digest of the export. This export is the same file as the `init` test of the Arena. If a step fails, or on a system that is not Linux, the script writes a message and trains on the other exports. Set RULEAN_PGO_NO_INIT=1 to skip this step.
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

# Makes the export of `init` in $work/init/Init.ndjson. Each command has its own check, because `set -e` does not stop a function that is the condition of `if`.
lean_version="4.36.0"
init_sha="93b61a432ed4241b1d2184de65354e0b98333bf4403a8d63922da18e10b430ba"
make_init() {
  local asset digest dir got
  case "$(uname -s)-$(uname -m)" in
    Linux-x86_64)
      asset="lean-$lean_version-linux"
      digest="2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
      ;;
    Linux-aarch64)
      asset="lean-$lean_version-linux_aarch64"
      digest="35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726"
      ;;
    *)
      echo "$0: no release of Lean for this system, the training set has no init" >&2
      return 1
      ;;
  esac
  command -v zstd >/dev/null || { echo "$0: zstd is not found, the training set has no init" >&2; return 1; }
  command -v sha256sum >/dev/null || { echo "$0: sha256sum is not found, the training set has no init" >&2; return 1; }
  dir="$work/init"
  mkdir -p "$dir/lean" || return 1
  curl -sSfL --retry 3 -o "$dir/lean.tar.zst" "https://github.com/leanprover/lean4/releases/download/v$lean_version/$asset.tar.zst" || return 1
  got="$(sha256sum "$dir/lean.tar.zst" | cut -d' ' -f1)" || return 1
  if [ "$got" != "$digest" ]; then
    echo "$0: the digest of $asset.tar.zst is $got, not $digest" >&2
    return 1
  fi
  tar --zstd -xf "$dir/lean.tar.zst" -C "$dir/lean" || return 1
  rm -f "$dir/lean.tar.zst"
  # leanexport runs `lean` to find the modules, so the bin directory of the release goes first on the path.
  (cd "$dir" && PATH="$(pwd -P)/lean/$asset/bin:$PATH" leanexport Init > Init.ndjson) || return 1
  rm -rf "$dir/lean"
  got="$(sha256sum "$dir/Init.ndjson" | cut -d' ' -f1)" || return 1
  if [ "$got" != "$init_sha" ]; then
    echo "$0: the digest of the init export is $got, not $init_sha" >&2
    return 1
  fi
}

init_export=""
if [ -z "${RULEAN_PGO_NO_INIT:-}" ]; then
  if make_init; then
    init_export="$work/init/Init.ndjson"
  else
    echo "$0: the training set has no init export" >&2
    rm -rf "$work/init"
  fi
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
for file in $init_export ${RULEAN_PGO_TRAIN:-}; do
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
