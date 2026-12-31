import BridgeClaims

/-! Specialization and parity for the final projection. The geometric input
is a family of factorizations, with projective representatives. The full
limit multiplicity is a conclusion, including when several roots coincide. -/
namespace Spectrum
open Lean.Grind
set_option autoImplicit false

/-- R may be a multiplicative monoid of converging sequences of polynomials.
    The values of sp lie in the rational function field of the special fiber.
    A is the common divisor on the moving line, B the remaining factor.
    c and d are normalizing scalars for the projective identity. -/
def limitFactors (R F : Type) [Mul R] [Field F] (p a : Nat) : Prop :=
  ∃ (sp : R → F) (H A B c d : R) (v : F → Int),
    (∀ x y, sp (x*y) = sp x * sp y) ∧
    c*H = d*((A*A)*B) ∧
    sp H ≠ 0 ∧ sp A ≠ 0 ∧ sp B ≠ 0 ∧ (sp c ≠ 0 ∨ sp d ≠ 0) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y) ∧
    (sp c ≠ 0 → v (sp c) = 0) ∧ (sp d ≠ 0 → v (sp d) = 0) ∧
    v (sp H) = p ∧ v (sp A) = a ∧ 0 ≤ v (sp B)

def LimitClaim : Prop :=
  ∀ (R F : Type) [Mul R] [Field F] (p a : Nat),
    limitFactors R F p a → 2*a ≤ p

def movingLines (R F : Type) [Mul R] [Field F] (s : List Order) (e : Nat) :=
  mass Order.l s = e ∧ mass Order.r s = e ∧
  ∀ u ∈ s, limitFactors R F u.p u.l ∧ limitFactors R F u.p u.r ∧
    ∃ y : Vector5 F, away y ∧ (0 < u.l → leftLine y) ∧ (0 < u.r → rightLine y)

/-- At a point of the polar support, the other polar section has order twice
    half. The signed difference can be negated by inverting the function.
    Above that place choose one point, with index ram and signed order val
    of the square root or its inverse. -/
structure Place where
  u : Order
  half : Nat
  ram : Nat
  val : Int

def squareOrder (x : Place) : Prop :=
  0 < x.ram ∧ (x.ram:Int) * ((x.u.p:Int) - 2*(x.half:Int)) = 2*x.val

def branchBound (xs : List Place) : Prop :=
  (∀ x ∈ xs, squareOrder x) ∧
  ((∃ x ∈ xs, x.u.p % 2 = 1) →
    ∃ g : Nat, g ≤ 1 ∧ (xs.map (fun x => x.ram-1)).sum ≤ 2*g+2)

def BranchClaim : Prop :=
  ∀ xs : List Place, branchBound xs → oddMass (xs.map Place.u) ≤ 4

/-- The extra point obstruction uses the same specialization and ramification
    as the projection. No base multiplicity of the projection is needed here. -/
def ExtraClaim : Prop :=
  ∀ (R F : Type) [Mul R] [Field F] (e : Nat) (inside : Prop) (xs : List Place),
    2 ≤ e → mass Order.p (xs.map Place.u) + 2 = 4*e → branchBound xs →
    (¬inside → (∃ u ∈ xs.map Place.u, 2 ≤ u.p) →
      movingLines R F (xs.map Place.u) e) → inside

def SpectrumClaim : Prop :=
  ∀ (R F : Type) [Mul R] [Field F] [IsCharP F 0] (js : List (Jet F))
    (k : Scalars F) (rs : List F) (e m D d : Nat) (onImage : Prop) (xs : List Place),
    (∀ j ∈ js, regular j) → hits leftLine js = hits rightLine js →
    e=1+hits leftLine js → m=1+(js.map Jet.mult).sum →
    D=2*m → 5 ≤ D+1 →
    rs.length+1=e → marked k rs → smallDegree k (2*(m-e)) →
    mass Order.p (xs.map Place.u)=D → branchBound xs →
    (¬onImage → (∃ u ∈ xs.map Place.u, 2 ≤ u.p) →
      movingLines R F (xs.map Place.u) e) →
    (onImage → projection D d) →
    onImage ∧ ((e=2 ∧ D=6 ∧ d=5) ∨ (e=3 ∧ D=10 ∧ d=9))
end Spectrum
