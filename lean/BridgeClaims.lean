import Claims

/-! Inputs and output of the local geometric reduction. See the accompanying
    theorem table for the global facts which supply these inputs. -/
namespace Spectrum
open Lean.Grind
set_option autoImplicit false

/-- Witt coordinates at a general point. X is (1,0,0,0,0) and X' is
    (0,0,0,1,0). The quadratic form is 2az + 2bc + d². -/
structure Vector5 (F : Type) where
  a : F
  b : F
  c : F
  d : F
  z : F

variable {F : Type} [Field F]
def pairing (x y : Vector5 F) :=
  x.a*y.z+x.z*y.a+x.b*y.c+x.c*y.b+x.d*y.d

def away (x : Vector5 F) := x.b ≠ 0 ∨ x.c ≠ 0 ∨ x.d ≠ 0 ∨ x.z ≠ 0
def leftLine (x : Vector5 F) := x.c=0 ∧ x.d=0 ∧ x.z=0
def rightLine (x : Vector5 F) := x.b=0 ∧ x.d=0 ∧ x.z=0

/-- Data at one off-diagonal zero. The four equations are the value,
    two partial derivatives and mixed derivative of the polar pairing. -/
structure Jet (F : Type) where
  y : Vector5 F
  v : Vector5 F
  k : F
  kx : F
  ky : F
  kxy : F
  mult : Nat

def regular (j : Jet F) : Prop :=
  away j.y ∧ pairing j.y j.y = 0 ∧ pairing j.y j.v = 0 ∧ pairing j.v j.v ≠ 0 ∧
  j.k = 0 ∧ j.y.z = j.k^2 ∧ j.y.d = 2*j.k*j.kx ∧
  j.v.z = 2*j.k*j.ky ∧ j.v.d = 2*(j.kx*j.ky+j.k*j.kxy) ∧
  (j.ky ≠ 0 → j.mult=1)

def LocalClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (j : Jet F), regular j →
    j.mult=1 ∧ j.kx ≠ 0 ∧ j.ky ≠ 0 ∧
    ((leftLine j.y ∧ ¬ rightLine j.y) ∨ (rightLine j.y ∧ ¬ leftLine j.y))

open Classical in
noncomputable def hits (line : Vector5 F → Prop) (js : List (Jet F)) :=
  (js.map fun j => if line j.y then 1 else 0 : List Nat).sum

def RowClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (js : List (Jet F)) (e m : Nat),
    (∀ j ∈ js, regular j) → hits leftLine js = hits rightLine js →
    e=1+hits leftLine js → m=1+(js.map Jet.mult).sum → m+1=2*e

/-- Inputs from simple distinct roots of the linear polynomials in T.
    These valuations are required to be additive only on nonzero base elements. -/
def marked (k : Scalars F) (rs : List F) :=
  rs.Nodup ∧ (∀ x ∈ rs, x ≠ 0 ∧ k.has (x*x)) ∧
  ∀ x ∈ rs, ∃ v : F → Int,
    v 1 = 0 ∧ v (x*x) = 1 ∧ (∀ y ∈ rs, y ≠ x → v (y*y) = 0) ∧
    ∀ a b, a ≠ 0 → b ≠ 0 → k.has a → k.has b → v (a*b) = v a + v b

def ParityClaim : Prop :=
  ∀ (F : Type) [Field F] (k : Scalars F) (rs : List F), marked k rs → separated k rs

/-- In Witt coordinates at an exterior center, the two conjugate lines
    can be taken as the two coordinate lines. The orders may include collisions. -/
def specializes (F : Type) [Field F] (s : List Order) (e : Nat) : Prop :=
  mass Order.l s = e ∧ mass Order.r s = e ∧
  ∀ u ∈ s, 2*u.l ≤ u.p ∧ 2*u.r ≤ u.p ∧
    ∃ y : Vector5 F, away y ∧ (0 < u.l → leftLine y) ∧ (0 < u.r → rightLine y)

/-- The projected system has a single base point. In the last affine chart,
    the three spatial entries have positive orders with one simple entry.
    An identically zero entry may use an order capped at D+1. -/
def projection (D d : Nat) : Prop :=
  ∃ i j r h : Nat, 0<i ∧ 0<j ∧ 0<r ∧ 0<h ∧
    (i=1 ∨ j=1 ∨ r=1) ∧ d + min (min i j) (min r h) = D

def ArithmeticInput (s : List Order) : Prop :=
  0 < oddMass s → ∃ g : Nat, oddMass s = 2*g+2 ∧ g ≤ 1

def BridgeClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (js : List (Jet F))
    (k : Scalars F) (rs : List F) (e m D d : Nat) (onImage : Prop) (s : List Order),
    (∀ j ∈ js, regular j) → hits leftLine js = hits rightLine js →
    e=1+hits leftLine js → m=1+(js.map Jet.mult).sum →
    D=2*m → 5 ≤ D+1 →
    rs.length+1=e → marked k rs → smallDegree k (2*(m-e)) →
    mass Order.p s=D → ArithmeticInput s →
    (¬onImage → (∃ u ∈ s, 2 ≤ u.p) → specializes F s e) →
    (onImage → projection D d) →
    onImage ∧ ((e=2 ∧ D=6 ∧ d=5) ∨ (e=3 ∧ D=10 ∧ d=9))
end Spectrum
