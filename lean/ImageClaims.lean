import Claims

/-! Ordinary geometric degree on a parametrized projective image, measured
    by the maximum number of distinct points in a proper hyperplane section.
    We work over any characteristic zero field admitting square roots.
    In particular these claims apply over the complex numbers. -/
namespace Spectrum.Image
open Lean.Grind
set_option autoImplicit false
variable {F : Type} [Field F]

structure Point (F : Type) where
  w : F
  x : F
  y : F
  z : F

def eval (a p : Point F) := a.w*p.w+a.x*p.x+a.y*p.y+a.z*p.z

def diff (p q : Point F) : Prop :=
  p.w*q.x ≠ q.w*p.x ∨ p.w*q.y ≠ q.w*p.y ∨ p.w*q.z ≠ q.w*p.z ∨
  p.x*q.y ≠ q.x*p.y ∨ p.x*q.z ≠ q.x*p.z ∨ p.y*q.z ≠ q.y*p.z

def P (x z : F) : Point F :=
  let (d,a,b,c,_) := ninth x z
  ⟨d,a,b+c,b-c⟩

def Q (x z : F) : Point F :=
  let (d,a,b,c,_) := fifth x z
  ⟨d,a,b,c⟩

/-- A list of distinct image points in a proper hyperplane section.
    Only one parameter above each point is needed. The parameter infinity
    is represented by [1:0], even if its image has another preimage. -/
def sectionSize (p : F → F → Point F) (n : Nat) : Prop :=
  ∃ (a : Point F) (l : List F) (infty : Bool),
    (∃ t, eval a (p t 1) ≠ 0) ∧
    (∀ t ∈ l, eval a (p t 1) = 0) ∧
    l.Pairwise (fun s t => diff (p s 1) (p t 1)) ∧
    (infty = true → eval a (p 1 0) = 0 ∧ ∀ t ∈ l, diff (p t 1) (p 1 0)) ∧
    n = l.length + infty.toNat

def hasDegree (p : F → F → Point F) (n : Nat) : Prop :=
  (∀ s t, s ≠ 0 ∨ t ≠ 0 → p s t ≠ ⟨0,0,0,0⟩) ∧
  sectionSize p n ∧ ∀ m, sectionSize p m → m ≤ n

def ImageClaim : Prop :=
  ∀ (F : Type) [Field F] [IsCharP F 0],
    (∀ x : F, ∃ y : F, y^2=x) →
    hasDegree (P (F:=F)) 9 ∧ hasDegree (Q (F:=F)) 5
end Spectrum.Image
