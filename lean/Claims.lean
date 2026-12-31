import Init

/-! Specifications for partial verification. See README for the geometric inputs. -/
namespace Spectrum
open Lean.Grind
set_option autoImplicit false

section
variable {F : Type} [Field F]

/-- Coefficients from a subfield of a function field. -/
structure Scalars (F : Type) [Field F] where
  has : F → Prop
  zero : has 0
  one : has 1
  add : ∀ {x y}, has x → has y → has (x+y)
  neg : ∀ {x}, has x → has (-x)
  mul : ∀ {x y}, has x → has y → has (x*y)
  inv : ∀ {x}, has x → has x⁻¹

def span (k : Scalars F) : List F → F → Prop
  | [], z => z = 0
  | x::xs, z => ∃ a t, k.has a ∧ span k xs t ∧ z = a*x + t

/-- Each leading coefficient of any relation on a suffix must be zero. -/
def free (k : Scalars F) : List F → Prop
  | [] => True
  | x::xs => free k xs ∧
      ∀ a t, k.has a → span k xs t → a*x + t = 0 → a = 0

/-- Distinct simple zeros of the affine factors in the pencil give this input.
    Every nonempty subproduct of the chosen square roots lies outside k. -/
def separated (k : Scalars F) (rs : List F) : Prop :=
  ∀ l, l.Sublist rs → l ≠ [] → ¬ k.has l.prod

def smallDegree (k : Scalars F) (b : Nat) : Prop :=
  ∀ vs, free k vs → vs.length ≤ b

def TowerClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (k : Scalars F) (rs : List F),
    (∀ x ∈ rs, k.has (x*x)) → separated k rs →
    ∃ vs, free k vs ∧ vs.length = 2^rs.length

def PencilClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (k : Scalars F) (rs : List F),
    rs ≠ [] → (∀ x ∈ rs, k.has (x*x)) → separated k rs →
      smallDegree k (2 * rs.length) → rs.length + 1 = 2 ∨ rs.length + 1 = 3

/-- Homogeneous ordinary coordinates are (D,A,B+C,B-C). The norm is N/D
    in the finite chart. At infinity each chart is evaluated at [1:0]. -/
def ninth (x z : F) : F × F × F × F × F :=
  let d := 9*(x^4+z^4)^2
  (z*d, 9*x*z^8-54*x^5*z^4+x^9, 18*x*z^8-2*x^9,
   12*x^3*z^2*(3*z^4-x^4), x^2*(x^4+9*z^4)^2)

def fifth (x z : F) : F × F × F × F × F :=
  (25*z*(x^2+z^2)^2, 10*z*(x^4-10*x^2*z^2+5*z^4),
   4*x*(x^4-25*z^4), x*(3*x^4-50*x^2*z^2+75*z^4),
   x^6-10*x^4*z^2+25*x^2*z^4+100*z^6)

def baseFree (p : F × F × F × F × F) : Prop :=
  p.1 = 0 → (p.2.1 ≠ 0 ∨ p.2.2.1 ≠ 0 ∨ p.2.2.2.1 ≠ 0) ∧ p.2.2.2.2 ≠ 0

def ModelsClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (x : F),
    baseFree (ninth x 1) ∧ baseFree (ninth (1:F) 0) ∧
    baseFree (fifth x 1) ∧ baseFree (fifth (1:F) 0) ∧
    (let (d,a,b,c,n) := ninth x 1
     a^2+(b+c)^2+(b-c)^2 = d*n) ∧
    (let (d,a,b,c,n) := fifth x 1
     a^2+b^2+c^2 = d*n)

def ChordClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (x y : F),
   (let (d,a,b,c,n) := ninth x 1
    let (e,u,v,w,m) := ninth y 1
    n*e + d*m - 2*(a*u+(b+c)*(v+w)+(b-c)*(v-w)) =
      (3*(x-y)*((x^2+4*x*y+y^2)^2+(3+x^2*y^2)^2))^2) ∧
   (let (d,a,b,c,n) := fifth x 1
    let (e,u,v,w,m) := fifth y 1
    n*e + d*m - 2*(a*u+b*v+c*w) =
      (5*(x-y)*(x^2*y^2+x^2+8*x*y+y^2+25))^2)
end

/-- Input from the degree-of-map formula, independently for the two images. -/
def DegreeClaim : Prop := ∀ a b f g : Nat,
  f*a = 9 → f ∣ 10 → g*b = 5 → g ∣ 6 → f = 1 ∧ a = 9 ∧ g = 1 ∧ b = 5

/-- Orders at a parameter in the polar and two limiting line divisors. -/
structure Order where
  p : Nat
  l : Nat
  r : Nat

def mass (f : Order → Nat) (s : List Order) := (s.map f).sum

def separatedLines (s : List Order) : Prop :=
  ∀ u ∈ s, 2*u.l ≤ u.p ∧ 2*u.r ≤ u.p ∧ (u.l = 0 ∨ u.r = 0)

def oddMass (s : List Order) := mass (fun u => u.p % 2) s

/-- An exterior real pole would give at most four odd orders by Faltings.
    A multiple zero supplies the two specialized lines by geometry. -/
def ExteriorClaim : Prop :=
  ∀ (e : Nat) (s : List Order), 2 ≤ e → mass Order.p s + 2 = 4*e →
    ( (∃ u ∈ s, 2 ≤ u.p) →
       mass Order.l s = e ∧ mass Order.r s = e ∧ separatedLines s ) →
    4 < oddMass s

/-- Conditional exit. The geometric inputs include the two-line row count,
    the specialization implication, the genus bound and the projection formula. -/
def ReductionClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (k : Scalars F) (rs : List F)
    (e d D : Nat) (onCurve : Prop) (s : List Order),
    rs ≠ [] → e = rs.length+1 → (∀ x ∈ rs, k.has (x*x)) →
    separated k rs → smallDegree k (2 * rs.length) →
    D+2 = 4*e → mass Order.p s = D → oddMass s ≤ 4 →
    (¬onCurve → (∃ u ∈ s, 2 ≤ u.p) →
       mass Order.l s = e ∧ mass Order.r s = e ∧ separatedLines s) →
    (onCurve → d+1 = D) → onCurve ∧ ((D = 6 ∧ d = 5) ∨ (D = 10 ∧ d = 9))
end Spectrum
