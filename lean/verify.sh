#!/usr/bin/env bash
# Run with Lean 4.33.1 and its bundled leanchecker on PATH.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lean --version
if ! lean --version | grep -q 'version 4.33.1,'; then
  printf '%s\n' 'Expected Lean 4.33.1.' >&2
  exit 2
fi
work="$(mktemp -d "${TMPDIR:-/tmp}/spectrum.XXXXXXXX")"
export LEAN_PATH="$work"
export LEAN_NUM_THREADS=1
trap 'printf "Inspect the build at %s if the run was interrupted.\n" "$work" >&2' ERR
for m in Claims ConicClaims ImageClaims BridgeClaims EndClaims LimitClaims LineClaims ArithmeticClaims Models Tower Projection Conics Hyperplane Fibres ImageDegree Bridge Limits Line Arithmetic Endpoints Acceptance; do
  echo "Building $m"
  lean -j1 -DwarningAsError=true -o "$work/$m.olean" "$m.lean"
done
# Keep specifications unchanged. The weak solution only gives a lower bound of 2.
cat >"$work/Negative.lean" <<'NEG'
import Projection
open Spectrum
def slack : Prop := ∀ (e : Nat) (s : List Order), 2 ≤ e → mass Order.p s + 2 = 4*e →
    ( (∃ u ∈ s, 2 ≤ u.p) →
       mass Order.l s = e ∧ mass Order.r s = e ∧ separatedLines s ) →
    2 < oddMass s
theorem weak : slack := by
  intro e s h1 h2 h3
  have := externalPole e s h1 h2 h3
  omega
theorem mustFail : ExteriorClaim := weak
NEG
if lean -j1 "$work/Negative.lean" >"$work/negative.log" 2>&1; then
  echo "Weak solution incorrectly accepted"; exit 1
fi
cat "$work/negative.log"
grep -qi 'type mismatch' "$work/negative.log"
grep -q 'ExteriorClaim' "$work/negative.log"
grep -q 'slack' "$work/negative.log"
echo "Negative test rejected as expected."
if [[ "${1:-}" == "--fresh" ]]; then
  leanchecker -v --fresh Acceptance
else
  leanchecker -v Claims ConicClaims ImageClaims BridgeClaims EndClaims LimitClaims LineClaims ArithmeticClaims Models Tower Projection Conics Hyperplane Fibres ImageDegree Bridge Limits Line Arithmetic Endpoints Acceptance
fi
echo "Kernel replay passed."
python3 -B - "$work" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
allowed = {n+'.olean' for n in 'Claims ConicClaims ImageClaims BridgeClaims EndClaims LimitClaims LineClaims ArithmeticClaims Models Tower Projection Conics Hyperplane Fibres ImageDegree Bridge Limits Line Arithmetic Endpoints Acceptance'.split()}
allowed |= {'Negative.lean','negative.log'}
files = list(p.iterdir())
assert {f.name for f in files} == allowed and all(f.is_file() and not f.is_symlink() for f in files)
for f in files:
    f.unlink()
p.rmdir()
PY
trap - ERR
echo "Done."
