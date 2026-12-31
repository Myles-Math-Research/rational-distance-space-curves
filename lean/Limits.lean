import LimitClaims
import Bridge

namespace Spectrum
open Lean.Grind
set_option autoImplicit false

theorem atLimit : LimitClaim := by
  intro R F _ _ p a data
  obtain ⟨sp,H,A,B,c,d,v,mul,eq,h,u,w,one,add,vc,vd,vh,va,vb⟩ := data
  have rel := congrArg sp eq
  rw [mul,mul,mul,mul] at rel
  have uu : sp A*sp A ≠ 0 := fun h0 => u ((Field.of_mul_eq_zero h0).resolve_left u)
  have uw : sp A*sp A*sp B ≠ 0 := fun h0 => w ((Field.of_mul_eq_zero h0).resolve_left uu)
  have nc : sp c ≠ 0 := by
    intro z
    have nd := one.resolve_left (fun n => n z)
    rw [z,Semiring.zero_mul] at rel
    exact uw ((Field.of_mul_eq_zero rel.symm).resolve_left nd)
  have nd : sp d ≠ 0 := by
    intro z
    rw [z,Semiring.zero_mul] at rel
    exact h ((Field.of_mul_eq_zero rel).resolve_left nc)
  have order := congrArg v rel
  rw [add _ _ nc h,add _ _ nd uw,add _ _ uu w,add _ _ u u,vc nc,vd nd,vh,va] at order
  omega

private theorem atBoth {R F : Type} [Mul R] [Field F] {s : List Order} {e : Nat}
    (h : movingLines R F s e) : specializes F s e := by
  refine ⟨h.1,h.2.1,?_⟩
  intro u hu
  obtain ⟨left,right,y⟩ := h.2.2 u hu
  exact ⟨atLimit R F u.p u.l left,atLimit R F u.p u.r right,y⟩

private theorem costs (xs : List Place) (bound : ∀ x ∈ xs, squareOrder x) :
    oddMass (xs.map Place.u) ≤ (xs.map (fun x => x.ram-1)).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    obtain ⟨pos,eq⟩ := bound x (by simp)
    have rest := ih (fun z hz => bound z (List.mem_cons_of_mem _ hz))
    have cost : x.u.p % 2 ≤ x.ram-1 := by
      by_cases r : x.ram=1
      · rw [r] at eq
        simp only [Int.natCast_one,Int.one_mul] at eq
        omega
      · omega
    simp only [oddMass,mass,List.map_cons,List.sum_cons] at *
    omega

private theorem emptyOdd (xs : List Place) (h : ¬ ∃ x ∈ xs, x.u.p % 2 = 1) :
    oddMass (xs.map Place.u) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (fun ⟨z,hz,hp⟩ => h ⟨z,List.mem_cons_of_mem _ hz,hp⟩)
    have zero : x.u.p % 2 ≠ 1 := fun he => h ⟨x,by simp,he⟩
    simp only [oddMass,mass,List.map_cons,List.sum_cons] at *
    omega

theorem atBranches : BranchClaim := by
  intro xs h
  by_cases someOdd : ∃ x ∈ xs, x.u.p % 2=1
  · obtain ⟨g,mg,limit⟩ := h.2 someOdd
    have := costs xs h.1
    omega
  · rw [emptyOdd xs someOdd]
    omega

private theorem parity (s : List Order) : oddMass s % 2 = mass Order.p s % 2 := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    simp only [oddMass,mass,List.map_cons,List.sum_cons] at *
    omega

theorem noExtra : ExtraClaim := by
  intro R F _ _ e inside xs lo degree arith limit
  apply Classical.byContradiction
  intro outside
  have maxOdd := atBranches xs arith
  have many := externalPole e (xs.map Place.u) lo degree (by
    intro rep
    obtain ⟨left,right,geom⟩ := atBoth (limit outside rep)
    refine ⟨left,right,?_⟩
    intro u hu
    obtain ⟨p,q,y,off,l,r⟩ := geom u hu
    refine ⟨p,q,?_⟩
    by_cases bl : 0 < u.l
    · by_cases br : 0 < u.r
      · have ll := l bl
        have rr := r br
        unfold leftLine at ll
        unfold rightLine at rr
        unfold away at off
        grind
      · omega
    · omega)
  omega

theorem fromFamilies : SpectrumClaim := by
  intro R F _ _ _ js k rs e m D d inside xs reg conjugate el ml degree spanFive
    len marks size total bound move project
  have low : ArithmeticInput (xs.map Place.u) := by
    intro odd
    have a := atBranches xs bound
    have b := parity (xs.map Place.u)
    refine ⟨oddMass (xs.map Place.u) / 2 - 1,?_⟩
    omega
  exact fromLocalData F js k rs e m D d inside (xs.map Place.u)
    reg conjugate el ml degree spanFive len marks size total low
    (fun h r => atBoth (move h r)) project

end Spectrum
