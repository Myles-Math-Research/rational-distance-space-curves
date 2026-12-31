import ConicClaims

namespace Spectrum
open Lean.Grind

set_option maxHeartbeats 3000000 in
theorem apolar : ApolarClaim := by
  intro F _ _ a b c d e f g h i u v w det hu q0 q1 q2 q3 q4
  let n := e*i-f*h
  let m := f*g-d*i
  let l := d*h-e*g
  have e1 : u*a*b+v*d*e+w*g*h=0 := by grind
  have e3 : u*b*c+v*e*f+w*h*i=0 := by grind
  have identity :
      u*((a*n+b*m+c*l)*(b*e-2*(a*f+c*d))) =
        (-2*f*n)*(u*a^2+v*d^2+w*g^2) +
        (e*n-2*f*m)*(u*a*b+v*d*e+w*g*h) +
        (e*m)*(u*(b^2+2*a*c)+v*(e^2+2*d*f)+w*(h^2+2*g*i)) +
        (e*l-2*d*m)*(u*b*c+v*e*f+w*h*i) +
        (-2*d*l)*(u*c^2+v*f^2+w*i^2) := by
    unfold n m l
    grind
  rw [q0, e1, q2, e3, q4] at identity
  simp only [Semiring.mul_zero,Semiring.add_zero] at identity
  exact (Field.of_mul_eq_zero ((Field.of_mul_eq_zero identity).resolve_left hu)).resolve_left det

theorem bezoutTrace : TraceClaim := by
  intro F _ a b c d e f eq
  grind

theorem mixed : MixedClaim := by
  intro F _ k kx ky kxy hk h
  have hz : k*k=0 := by grind
  have hzero := (Field.of_mul_eq_zero hz).elim id id
  constructor <;> intro he <;> grind
end Spectrum
