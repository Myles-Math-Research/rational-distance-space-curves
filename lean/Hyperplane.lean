import ImageClaims

namespace Spectrum.Image
open Lean.Grind
set_option autoImplicit false
variable {F : Type} [Field F]

/-- Degree at most n via Horner's rule. -/
inductive Bound : Nat → (F → F) → Prop where
  | const (a : F) : Bound 0 (fun _ => a)
  | step {n : Nat} {g : F → F} (a : F) : Bound n g → Bound (n+1) (fun t => a+t*g t)

private theorem divide {n : Nat} {f : F → F} (h : Bound (n+1) f) (r : F) :
    ∃ g, Bound n g ∧ ∀ x, f x - f r = (x-r)*g x := by
  induction n generalizing f with
  | zero =>
    cases h with
    | step a hg =>
      cases hg with
      | const b => exact ⟨_,Bound.const b,by intro x; grind⟩
  | succ n ih =>
    cases h with
    | @step _ g a hg =>
      obtain ⟨p,hp,eq⟩ := ih hg
      refine ⟨_,Bound.step (g r) hp,?_⟩
      intro x
      have := eq x
      grind

theorem roots {n : Nat} {f : F → F} (h : Bound n f) (nontriv : ∃ t, f t ≠ 0)
    (l : List F) (nd : l.Nodup) (zero : ∀ x ∈ l, f x = 0) : l.length ≤ n := by
  induction n generalizing l f with
  | zero =>
    cases h with
    | const a =>
      cases l with
      | nil => exact Nat.le_refl 0
      | cons r rs =>
        obtain ⟨t,ht⟩ := nontriv
        exact False.elim (ht (zero r (by simp)))
  | succ n ih =>
    cases l with
    | nil => simp
    | cons r rs =>
      obtain ⟨g,hg,eq⟩ := divide h r
      have hr := zero r (by simp)
      obtain ⟨t,ht⟩ := nontriv
      have hgt : g t ≠ 0 := by
        intro e
        have := eq t
        grind
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      apply Nat.succ_le_succ
      apply ih hg ⟨t,hgt⟩ rs tail
      intro x hx
      have hxr : x-r ≠ 0 := by
        intro he
        have eqxr : x=r := by grind
        exact fresh (eqxr ▸ hx)
      have hz := zero x (List.mem_cons_of_mem _ hx)
      have hb : (x-r)*g x=0 := by rw [← eq x,hz,hr]; grind
      exact (Field.of_mul_eq_zero hb).resolve_left hxr

theorem upper {p : F → F → Point F} {n m : Nat}
    (gen : ∀ a, Bound (n+1) (fun t => eval a (p t 1)))
    (special : ∀ a, eval a (p 1 0) = 0 → Bound n (fun t => eval a (p t 1)))
    (h : sectionSize p m) : m ≤ n+1 := by
  obtain ⟨a,l,infty,proper,zero,dist,hi,rfl⟩ := h
  have nd : l.Nodup := by
    apply List.Pairwise.imp _ dist
    intro x y hd eq
    subst y
    simp [diff] at hd
  cases infty with
  | false =>
    have := roots (gen a) proper l nd zero
    simpa using this
  | true =>
    have := roots (special a (hi rfl).1) proper l nd zero
    exact Nat.succ_le_succ this

private theorem decompP (a : Point F) (t : F) :
    eval a (P t 1) =
    9*a.w+t*((9*a.x+18*a.y+18*a.z)+t*(0+t*(36*(a.y-a.z)+t*(18*a.w+
    t*((-54)*a.x+t*(0+t*((-12)*(a.y-a.z)+t*(9*a.w+t*eval a (P 1 0))))))))) := by
  simp only [eval,P,ninth]
  grind

private theorem decompQ (a : Point F) (t : F) :
    eval a (Q t 1) =
    (25*a.w+50*a.x)+t*((-100)*a.y+75*a.z+t*((50*a.w-100*a.x)+
    t*((-50)*a.z+t*((25*a.w+10*a.x)+t*eval a (Q 1 0))))) := by
  simp only [eval,Q,fifth]
  grind

theorem upperP (m : Nat) (h : sectionSize (P (F:=F)) m) : m ≤ 9 := by
  apply upper (n:=8) _ _ h
  · intro a
    simp only [decompP]
    repeat first | apply Bound.step | apply Bound.const
  · intro a e
    simp only [decompP,e,Semiring.mul_zero,Semiring.add_zero]
    repeat first | apply Bound.step | apply Bound.const

theorem upperQ (m : Nat) (h : sectionSize (Q (F:=F)) m) : m ≤ 5 := by
  apply upper (n:=4) _ _ h
  · intro a
    simp only [decompQ]
    repeat first | apply Bound.step | apply Bound.const
  · intro a e
    simp only [decompQ,e,Semiring.mul_zero,Semiring.add_zero]
    repeat first | apply Bound.step | apply Bound.const
end Spectrum.Image
