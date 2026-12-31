import Init

namespace Spectrum
open Lean.Grind

/-- If three independent binary quadratics satisfy a square relation, their
    coefficient vectors are pairwise orthogonal for the discriminant pairing.
    The other two pairs follow by permutation. -/
def ApolarClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (a b c d e f g h i u v w : F),
    a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g) ≠ 0 → u ≠ 0 →
    u*a^2+v*d^2+w*g^2=0 →
    2*(u*a*b+v*d*e+w*g*h)=0 →
    u*(b^2+2*a*c)+v*(e^2+2*d*f)+w*(h^2+2*g*i)=0 →
    2*(u*b*c+v*e*f+w*h*i)=0 →
    u*c^2+v*f^2+w*i^2=0 →
    b*e-2*(a*f+c*d)=0

/-- A cubic Bezoutian A has entries a,b,c / b,d,e / c,e,f. For J
    the discriminant matrix, the second elementary invariant of J*A
    vanishes. The trace-of-square form is used. -/
def TraceClaim : Prop :=
  ∀ (F : Type) [Field F] (a b c d e f : F),
    a*f-b*e+c*(d-c)=0 →
    ((-2*c)^2 + (-2*e)*b + (-2*f)*(-2*a)) +
    (b*(-2*e)+d^2+e*(-2*b)) +
    ((-2*a)*(-2*f)+(-2*b)*e+(-2*c)^2) = (d-4*c)^2

/-- If K has zero constant coefficient, the mixed coefficient of K^2
    detects both first derivatives. -/
def MixedClaim : Prop :=
  ∀ (F : Type) [Field F] (k kx ky kxy : F),
    k^2=0 → 2*(kx*ky+k*kxy) ≠ 0 → kx ≠ 0 ∧ ky ≠ 0

end Spectrum
