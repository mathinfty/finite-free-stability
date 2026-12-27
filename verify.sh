#!/usr/bin/env bash
# Pass an absolute or relative path to a clean, pinned FiniteFreeCurves checkout.
# Full replay, including transitive dependencies: EXPORT=1 bash verify.sh /path/to/ffc
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?Pass a path to the pinned FiniteFreeCurves checkout}"
upstream="$PWD"
[[ "$(git rev-parse HEAD)" = 09f98c8e56d7400042ab483dad58cda14842073f ]]
git diff --quiet HEAD -- FiniteFreeCurves ToMathlib Walsh Fujie HeltonVinnikov lean-toolchain lakefile.toml lake-manifest.json
printf 'FiniteFreeCurves %s\n' "$(git rev-parse HEAD)"
lean --version | grep 'version 4.36.0'
if [[ "${SKIP_UPSTREAM:-0}" != 1 ]]; then
  lake build FiniteFreeCurves.Outlook.Stability FiniteFreeCurves.Convolution.Permutation
fi
[[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
printf 'mathlib %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
libpath="$(lake env printenv LEAN_PATH)"
abs=()
IFS=: read -ra paths <<< "$libpath"
for d in "${paths[@]}"; do
  if [[ -n "$d" ]]; then abs+=("$(realpath -m "$d")"); fi
done
work="$(mktemp -d "${TMPDIR:-/tmp}/ff-stability-XXXXXXXX")"
printf 'Fresh module directory %s\n' "$work"
export LEAN_PATH="$work:$(IFS=:; echo "${abs[*]}")"
export LEAN_NUM_THREADS=1
cd "$root"
for mod in SharpStability SharpOptimality; do
  sha256sum "$mod.lean"
  lean -j1 -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean"
done
sha256sum Statements.lean
lean -j1 -DwarningAsError=true Statements.lean
printf 'Clean elaboration complete.\n'
cd "$work"
for mod in SharpStability SharpOptimality; do
  leanchecker -v "$mod"
done
printf 'Both modules replayed by leanchecker.\n'
if [[ -n "${LEAN4LEAN_DIR:-}" ]]; then
  checker="$LEAN4LEAN_DIR"
  [[ "$checker" = /* && -x "$checker/.lake/build/bin/lean4lean" ]]
  [[ "$(git -C "$checker" rev-parse HEAD)" = d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436 ]]
  git -C "$checker" diff --quiet HEAD
  sha256sum "$checker/.lake/build/bin/lean4lean"
  for mod in SharpStability SharpOptimality; do
    "$checker/.lake/build/bin/lean4lean" -v "$mod"
  done
  printf 'Both modules replayed by Lean4Lean.\n'
fi
if [[ "${EXPORT:-0}" == 1 ]]; then
  pred=(HHS.sharp_pos HHS.stabilityConjecture HHS.isStabilityConstant
    HHS.stam_stability HHS.fisher_stability HHS.energy_eq HHS.sharp_dual
    HHS.greatest_uniform HHS.uniform_upper HHS.best_greatest
    HHS.best_lower HHS.best_limit HHS.best_infimum)
  printf 'Exporting %s\n' "${pred[*]}"
  leanexport SharpOptimality -- "${pred[@]}" > hh.ndjson
  wc -lc hh.ndjson
  sha256sum hh.ndjson
  head -n 1 hh.ndjson
  leanchecker --from-export hh.ndjson
  nanoda_bin --help | sed -n '1p'
  nanoda_bin "$root/nanoda.json"
  printf 'Full proof closure accepted by both checkers.\n'
fi
printf 'Outputs retained in %s\n' "$work"
