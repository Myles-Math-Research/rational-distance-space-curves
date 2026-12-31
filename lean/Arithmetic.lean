import ArithmeticClaims

namespace Spectrum
open Lean.Grind
set_option autoImplicit false

variable {F : Type} [Field F]

private theorem solveIn (k : Scalars F) (c x : F) (hc : k.has c) (nc : c ≠ 0)
    (hy : k.has (c*x)) : k.has x := by
  have h := k.mul hy (k.inv hc)
  have := Field.mul_inv_cancel nc
  rwa [show c*x*c⁻¹=x by grind] at h

private theorem midIn (k : Scalars F) (x : Nat → F) (n : Nat)
    (small : ∀ i, i<n → k.has (x i)) (j : Nat) (hj : j<n) :
    k.has (innerSum x n j) := by
  induction j with
  | zero => exact k.zero
  | succ j ih =>
    rw [innerSum]
    exact k.add (ih (by omega)) (k.mul (small _ hj) (small _ (by omega)))

theorem descendSquare : DescentClaim := by
  intro F _ _ k x first square n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · rw [h,first]; exact k.one
    have pos : 0<n := by omega
    have hs := k.add (square n pos) (k.neg (midIn k x n ih (n-1) (by omega)))
    rw [first,show 1*x n+x n*1+innerSum x n (n-1) + -innerSum x n (n-1) =
        (1+1)*x n by grind] at hs
    exact solveIn _ _ _ (k.add k.one k.one) (by grind) hs

theorem recoverMark : MarkClaim := by
  intro F _ _ k T b R x y z hx hy hz
  have c2 := k.add k.one k.one
  have c3 : k.has 3 := by rw [show (3:F) = 1+1+1 by grind]; exact k.add c2 k.one
  have c4 : k.has 4 := by rw [show (4:F) = (1+1)*(1+1) by grind]; exact k.mul c2 c2
  have c16 : k.has 16 := by rw [show (16:F)=4*4 by grind]; exact k.mul c4 c4
  have c27 : k.has 27 := by rw [show (27:F)=3*3*3 by grind]; exact k.mul (k.mul c3 c3) c3
  have c36 : k.has 36 := by rw [show (36:F)=3*3*4 by grind]; exact k.mul (k.mul c3 c3) c4
  rw [hx,hy]
  constructor
  · rintro ⟨o,p,q⟩
    have t := solveIn k _ _ c36 (by grind) o
    have z3 := k.mul c3 q
    rw [hz] at z3
    have w := k.add (solveIn k _ _ c4 (by grind) z3) (k.neg (k.mul c27 (k.mul t t)))
    rw [show 2*R+27*T^2 + -(27*(T*T)) = (1+1)*R by grind] at w
    exact ⟨t,solveIn k _ _ c16 (by grind) p,solveIn k _ _ c2 (by grind) w⟩
  · rintro ⟨t,p,q⟩
    refine ⟨k.mul c36 t,k.mul c16 p,solveIn k 3 z c3 (by grind) ?_⟩
    rw [hz, show (2:F)=1+1 by grind,show T^2 = T*T by grind]
    exact k.mul c4 (k.add (k.mul c2 q) (k.mul c27 (k.mul t t)))

theorem similarityIndex : SimilarityClaim := by
  intro F _ k j ne
  constructor
  · intro h
    exact ⟨j,j*j,j*j*j,ne,h,k.mul h h,k.mul (k.mul h h) h,by grind,by grind⟩
  · rintro ⟨T,b,R,n,t,_,r,_,e⟩
    have nz : T*T ≠ 0 := fun z => n ((Field.of_mul_eq_zero z).resolve_left n)
    exact solveIn k (T*T) j (k.mul t t) nz (by rwa [show T*T*j = R by grind])

theorem inverseGraph : InverseClaim := by
  intro F _ _ a
  constructor
  · rintro (⟨_,_⟩|⟨_,q⟩)
    · grind
    · have := Field.of_mul_eq_zero q
      grind
  · intro h
    right
    grind

theorem eigenvalues : EigenClaim := by
  intro F _ _ x y z a b c h
  refine ⟨?_,?_,?_⟩
  · intro eq
    have u : z^3 = -8*x^3 := by grind
    grind
  · intro eq
    have u : x^3 = -8*y^3 := by grind
    grind
  · intro eq
    have u : y^3 = -8*z^3 := by grind
    grind
end Spectrum
