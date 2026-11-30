#!/usr/bin/env bash
# Run leanprover/comparator on comparator.json (the challenge WaveTurbulenceChallenge.lean against
# the solution WaveTurbulenceSolution.lean), including the NanoDa kernel.
# Verification script, released under Apache-2.0. Adapted from scripts/verify_comparator.sh of
# scottnarmstrong/elboim-sly (Apache-2.0); modified for this repository (configuration path, cache
# variable, artifact removal, messages).
# Usage: scripts/verify_comparator.sh
#
# Requirements: Linux, with `landrun` (the comparator's sandbox) and `nanoda_bin` (a second, independent
# kernel); elan with the toolchain of ./lean-toolchain; git and python3. On the first call the pinned
# comparator and lean4export commits below are cloned and built in the cache; their lean-toolchain
# must equal ./lean-toolchain. The project's dependencies must already be fetched (for Mathlib,
# `lake exe cache get`).
#
# This approximates the check of the Palomar registry, which runs `lake comparator`: the same judge,
# merged into Lake as of Lean v4.35.0 and sandboxed with bubblewrap instead of landrun. Where
# bubblewrap is installed, `lake comparator` (add `--paranoid` to run every external kernel bundled
# with Lean) runs the registry's judge directly. On a machine with neither sandbox (e.g. macOS),
# `lake comparator --inadvisably-no-sandbox --paranoid` gives the same verdict, but it executes the
# solution's build unsandboxed, so it is for trusted code only.
#
# Environment:
#   COMPARATOR_BIN, COMPARATOR_LEAN4EXPORT  existing toolchain-compatible binaries (otherwise the
#                                           pinned commits below are cloned and built in the cache)
#   COMPARATOR_LANDRUN, COMPARATOR_NANODA   landrun and nanoda_bin (default: found in PATH)
#   WAVETURBULENCE_COMPARATOR_CACHE         tool cache (default: ~/.cache/waveturbulence-comparator)
#   COMPARATOR_BUILD_LOCK                   optional lock file; the prebuild then runs under flock
#   LEAN_NUM_THREADS                        threads for the prebuild and the comparator (default 2)
set -euo pipefail
if [ "$#" -ne 0 ]; then
  echo "usage: scripts/verify_comparator.sh" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
config=comparator.json
cache=${WAVETURBULENCE_COMPARATOR_CACHE:-"$HOME/.cache/waveturbulence-comparator"}
comparator_commit=865edc14486c3388e9225daa971da8e157488c3e
lean4export_commit=5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe

# Use pinned builds: globally installed exporters may use another .olean format.
# Explicit overrides may point to existing toolchain-compatible binaries.
comparator=${COMPARATOR_BIN:-"$cache/comparator/.lake/build/bin/comparator"}
lean4export=${COMPARATOR_LEAN4EXPORT:-"$cache/lean4export/.lake/build/bin/lean4export"}
checkout_tool() {
  local name=$1 commit=$2
  mkdir -p "$cache"
  [ -d "$cache/$name/.git" ] || git clone -q --filter=blob:none \
    "https://github.com/leanprover/$name.git" "$cache/$name"
  git -C "$cache/$name" fetch -q --depth 1 origin "$commit"
  git -C "$cache/$name" checkout -q --detach "$commit"
  [ "$(tr -d '[:space:]' < "$cache/$name/lean-toolchain")" = \
    "$(tr -d '[:space:]' < "$root/lean-toolchain")" ] || {
    echo "error: $name toolchain differs from the project's" >&2; exit 1;
  }
  [ -x "$cache/$name/.lake/build/bin/$name" ] || \
    (cd "$cache/$name" && LEAN_NUM_THREADS=2 nice -n 10 lake build "$name")
}
if [ -z "${COMPARATOR_BIN:-}" ]; then
  checkout_tool comparator "$comparator_commit"
  comparator="$cache/comparator/.lake/build/bin/comparator"
fi
if [ -z "${COMPARATOR_LEAN4EXPORT:-}" ]; then
  checkout_tool lean4export "$lean4export_commit"
  lean4export="$cache/lean4export/.lake/build/bin/lean4export"
fi
landrun=${COMPARATOR_LANDRUN:-$(command -v landrun || true)}
nanoda=${COMPARATOR_NANODA:-$(command -v nanoda_bin || true)}
for tool in "$comparator" "$lean4export" "$landrun" "$nanoda"; do
  [ -n "$tool" ] && [ -x "$tool" ] || {
    echo "error: comparator, lean4export, landrun and nanoda_bin must be executable" >&2
    exit 1
  }
done

cd "$root"
[ -f "$config" ] || { echo "error: $config not found" >&2; exit 1; }

mapfile -t modules < <(python3 -I -c \
  'import json,sys; c=json.load(open(sys.argv[1])); print(c["challenge_module"]); print(c["solution_module"])' \
  "$config")
[ ${#modules[@]} -eq 2 ] || { echo "error: invalid comparator config" >&2; exit 1; }
# Discard only the artifacts of the challenge and the solution, so that both are freshly built.
for module in "${modules[@]}"; do
  path=${module//.//}
  rm -f "$root/.lake/build/lib/lean/$path".* "$root/.lake/build/ir/$path".*
done
echo "=== comparator: $config (${modules[0]} against ${modules[1]})"
# Prebuild with bounded parallelism (this also builds the library if it is not yet built);
# comparator's sandboxed builds then find warm artifacts.
prebuild=(lake build "${modules[@]}")
if [ -n "${COMPARATOR_BUILD_LOCK:-}" ]; then
  prebuild=(flock "$COMPARATOR_BUILD_LOCK" "${prebuild[@]}")
fi
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} nice -n 10 "${prebuild[@]}" < /dev/null || {
  echo "=== $config: FAIL (build)"; exit 1;
}
if COMPARATOR_LEAN4EXPORT="$lean4export" COMPARATOR_NANODA="$nanoda" \
  COMPARATOR_LANDRUN="$landrun" LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2} \
  nice -n 10 lake env "$comparator" "$config"; then
  echo "=== $config: PASS"
else
  echo "=== $config: FAIL"; exit 1
fi
