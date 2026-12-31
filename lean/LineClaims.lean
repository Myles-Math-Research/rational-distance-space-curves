import Claims

namespace Spectrum
open Lean.Grind
set_option autoImplicit false

variable {F : Type} [Field F]
structure CircleData (F : Type) where
  foot : F
  radiusSq : F

def support (x : CircleData F) (t : F) := (t-x.foot)^2 + x.radiusSq = 0

/-- k is the rational base field, F can be the complex numbers.
    These monic quadratics have positive radius squared and no rational root. -/
def transverse (k : Scalars F) (x : CircleData F) :=
  k.has x.foot ∧ k.has x.radiusSq ∧ (∀ t, support x t → ¬ k.has t) ∧
  ∃ t u, support x t ∧ support x u ∧ t ≠ u

def SameClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (k : Scalars F) (x y : CircleData F) (t : F),
    transverse k x → transverse k y → support x t → support y t → x = y

def single (x y z : CircleData F) (t : F) :=
  (support x t ∧ ¬support y t ∧ ¬support z t) ∨
  (support y t ∧ ¬support z t ∧ ¬support x t) ∨
  (support z t ∧ ¬support x t ∧ ¬support y t)

/-- The input is Riemann--Hurwitz and Faltings for the product of three
    quadratics, counting places in exactly one support. Empty sets may use dummy centers. -/
def CoverClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (k : Scalars F) (S : CircleData F → Prop),
    (∀ x, S x → transverse k x) →
    (∀ x y z, S x → S y → S z → ∀ l : List F, l.Nodup →
      (∀ t ∈ l, single x y z t) → l.length ≤ 4) →
    ∃ a b, ∀ x, S x → x=a ∨ x=b

end Spectrum
