import Claims

namespace Spectrum
open Lean.Grind
set_option autoImplicit false
variable {F : Type} [Field F]

/-- Inner terms in the coefficient of degree n of the square of a series.
    In the paper use reversed powers in both variables. Substitute z and z^N
    with N larger than twice the bidegree to prevent carries. -/
def innerSum (x : Nat → F) (n : Nat) : Nat → F
  | 0 => 0
  | j+1 => innerSum x n j + x (j+1) * x (n-(j+1))

def DescentClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (k : Scalars F) (x : Nat → F), x 0 = 1 →
    (∀ n, 0<n → k.has (x 0*x n + x n*x 0 + innerSum x n (n-1))) →
    ∀ n, k.has (x n)

/-- The second coefficient (indexed by the power) is 36T, the first is
    16b and the constant term is 4(2R+27T^2)/3. -/
def MarkClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (k : Scalars F) (T b R a₂ a₁ a₀ : F),
    a₂ = 36*T → a₁ = 16*b → 3*a₀ = 4*(2*R+27*T^2) →
    (k.has a₂ ∧ k.has a₁ ∧ k.has a₀ ↔ k.has T ∧ k.has b ∧ k.has R)

def SimilarityClaim : Prop :=
  ∀ (F : Type) [Field F] (k : Scalars F) (j : F), j ≠ 0 →
    (k.has j ↔ ∃ T b R, T ≠ 0 ∧ k.has T ∧ k.has b ∧ k.has R ∧
      b*b=T*R ∧ j*(T*T)=R)

/-- For the inverse pair, rank five means two geometric zero entries.
    The two outer entries are units, the central entry is nonzero over
    the reals. Exactly one of the two remaining pairs must vanish. -/
def InverseClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (a : F),
    ((-2*(a+1)=0 ∧ (a+1)*(a+3)≠0) ∨
     (-2*(a+1)≠0 ∧ (a+1)*(a+3)=0)) ↔ a= -3

/-- Eigenvalues of the inverse of the normalized L with trace zero. -/
def EigenClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0] (x y z : F),
    x^3=1 → y^3=1 → z^3=1 → x+y+z=0 → x≠y ∧ y≠z ∧ x≠z

end Spectrum
