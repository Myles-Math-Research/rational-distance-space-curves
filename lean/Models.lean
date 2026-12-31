import Claims

namespace Spectrum
open Lean.Grind
set_option autoImplicit false

set_option maxHeartbeats 3000000 in
theorem noBaseAndNorm : ModelsClaim := by
  intro F _ _ x
  simp only [baseFree, ninth, fifth]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd
    have hh : x^4+1 = 0 := by
      have h : (x^4+1)*(x^4+1) = 0 := by grind
      exact (Field.of_mul_eq_zero h).elim id id
    constructor
    · right; left; grind
    · grind
  · grind
  · intro hd
    have hh : x^2+1 = 0 := by
      have h : (x^2+1)*(x^2+1) = 0 := by grind
      exact (Field.of_mul_eq_zero h).elim id id
    constructor
    · left; grind
    · grind
  · grind
  · grind
  · grind

set_option maxHeartbeats 4000000 in
theorem polarSquares : ChordClaim := by
  intro F _ _ x y
  simp only [ninth, fifth]
  constructor <;> grind

theorem coprimeDegrees : DegreeClaim := by
  intro a b f g ha hf hb hg
  have ef := Nat.eq_one_of_dvd_one (show f ∣ 1 from
    Nat.dvd_sub hf (show f ∣ 9 from ⟨a, ha.symm⟩))
  have eg := Nat.eq_one_of_dvd_one (show g ∣ 1 from
    Nat.dvd_sub hg (show g ∣ 5 from ⟨b, hb.symm⟩))
  subst f g
  simp_all
end Spectrum
