import ImageClaims

namespace Spectrum
open Lean.Grind
open Image
set_option autoImplicit false

def affine (p : Point Rat) : Rat × Rat × Rat := (p.x/p.w,p.y/p.w,p.z/p.w)
def distance2 (p q : Rat × Rat × Rat) :=
  (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2
def offset (p q : Rat × Rat × Rat) := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def triple (a b c : Rat × Rat × Rat) :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-a.2.1*(b.1*c.2.2-b.2.2*c.1)+
  a.2.2*(b.1*c.2.1-b.2.1*c.1)

def realizes (p : Rat → Rat → Point Rat) :=
  let f := fun x => affine (p x 1)
  (∀ x, (p x 1).w ≠ 0) ∧
  (∀ x y, ∃ d : Rat, 0 ≤ d ∧ distance2 (f x) (f y) = d^2 ∧ (d=0 → x=y)) ∧
  (∀ x y, f x = f y → x=y) ∧
  triple (offset (f 1) (f 0)) (offset (f 2) (f 0)) (offset (f 3) (f 0)) ≠ 0

def BothModels : Prop := realizes P ∧ realizes Q ∧ ImageClaim

/-- The non-base contribution of a line is a common divisor A.
    In a polynomial ring, keep the divisor before taking linear combinations. -/
def PencilFactor : Prop :=
  ∀ (F : Type) [CommRing F] (A r s u v : F),
    (∃ b, u*(A*r)^2 + v*(A*s)^2=A^2*b)

/-- The intersection of the two row spans has dimension at most one
    by vanishing on their union. The rank is even by skew symmetry.
    The conic and degree-one cases use multiplicativity of curve degrees. -/
def SpanClaim : Prop :=
  ∀ e m r dimInt twice b f : Nat,
    (e=2 ∨ e=3) → m+1=2*e →
    dimInt ≤ 1 → 2*e ≤ r+dimInt → r=2*twice → r ≤ m+1 →
    1 ≤ f → f*(e-1)+b=e-1 →
    r=m+1 ∧ f=1 ∧ b=0

/-- Four independent anchors give rational Gram entries from six distances.
    This statement records the polarization identity in any characteristic. -/
def GramClaim : Prop :=
  ∀ (F : Type) [CommRing F] (x y z X Y Z : F),
    x^2+y^2+z^2 + (X^2+Y^2+Z^2) -
      ((x-X)^2+(y-Y)^2+(z-Z)^2) = 2*(x*X+y*Y+z*Z)

/-- Valuation ramification and Riemann--Hurwitz inputs for five odd places.
    d is the number of sheets. c is twice the total ramification. -/
def MovingClaim : Prop :=
  ∀ d g c : Nat, 0<d → 5*d ≤ c → c+4 ≤ 4*g+4*d → 1 < g
end Spectrum
