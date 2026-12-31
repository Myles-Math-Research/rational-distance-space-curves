import Hyperplane
import Fibres

namespace Spectrum.Image
open Lean.Grind
set_option autoImplicit false
variable {F : Type} [Field F]

private theorem distinctRows (l : List F) (r : F → Prop) (p : F → Point F)
    (nd : l.Nodup) (all : ∀ x ∈ l, r x)
    (sep : ∀ x y, r x → r y → x ≠ y → diff (p x) (p y)) :
    l.Pairwise (fun x y => diff (p x) (p y)) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ha := all a (by simp)
    have hs := fun x hx => all x (List.mem_cons_of_mem _ hx)
    refine List.pairwise_cons.mpr ⟨?_, ih tail hs⟩
    intro x hx
    exact sep a x ha (hs x hx) (fun he => fresh (he.symm ▸ hx))

private theorem separate (p q : Point F) (u v a b : F) (hp : p.w ≠ 0) (hq : q.w ≠ 0)
    (h : a*p.y+b*p.z=u*p.w) (g : a*q.y+b*q.z=v*q.w) (ne : u ≠ v) : diff p q := by
  by_cases e : p.w*q.y = q.w*p.y
  · by_cases f : p.w*q.z = q.w*p.z
    · have hz : (u-v)*(p.w*q.w)=0 := by grind
      have nw : p.w*q.w ≠ 0 := fun he => hq ((Field.of_mul_eq_zero he).resolve_left hp)
      have := (Field.of_mul_eq_zero hz).resolve_right nw
      exact False.elim (ne (by grind))
    · exact Or.inr (Or.inr (Or.inl f))
  · exact Or.inr (Or.inl e)

variable [IsCharP F 0]

private theorem lowerP (sq : ∀ x : F, ∃ y : F, y^2=x) :
    sectionSize (P (F:=F)) 9 := by
  obtain ⟨l,nl,nd,all⟩ := samplesP sq
  refine ⟨⟨0,1,0,0⟩,l,false,⟨1,?_⟩,?_,?_,by simp,by simp [nl]⟩
  · simp only [eval,P,ninth]; grind
  · intro x hx
    have := (lawP x (all x hx)).1
    unfold eval
    grind
  · refine distinctRows l onP (fun x => P x 1) nd all ?_
    intro x y hx hy ne
    obtain ⟨_,nz,h⟩ := lawP x hx
    obtain ⟨_,nw,g⟩ := lawP y hy
    exact separate _ _ (keyP x) (keyP y) 16 16 nz nw (by grind) (by grind)
      (fun e => ne (keyPinj x y hx hy e))

private theorem lowerQ (sq : ∀ x : F, ∃ y : F, y^2=x) :
    sectionSize (Q (F:=F)) 5 := by
  obtain ⟨l,nl,nd,all⟩ := samplesQ sq
  refine ⟨⟨0,0,1,0⟩,l,false,⟨1,?_⟩,?_,?_,by simp,by simp [nl]⟩
  · simp only [eval,Q,fifth]; grind
  · intro x hx
    have := (lawQ x (all x hx)).1
    unfold eval
    grind
  · refine distinctRows l onQ (fun x => Q x 1) nd all ?_
    intro x y hx hy ne
    obtain ⟨_,nz,h⟩ := lawQ x hx
    obtain ⟨_,nw,g⟩ := lawQ y hy
    exact separate _ _ (keyQ x) (keyQ y) 0 9 nz nw (by grind) (by grind)
      (fun e => ne (keyQinj x y hx hy e))

private theorem noBaseP (s t : F) (h : s ≠ 0 ∨ t ≠ 0) : P s t ≠ ⟨0,0,0,0⟩ := by
  intro hz
  simp only [P,ninth,Point.mk.injEq] at hz
  by_cases ht : t=0
  · subst t
    have := Field.of_pow_eq_zero s 9 (by grind)
    grind
  have z : t*((s^4+t^4)^2)=0 := by grind
  have e := Field.of_pow_eq_zero _ 2 ((Field.of_mul_eq_zero z).resolve_left ht)
  have et : t^8=s^8 := by rw [show t^8=(t^4)^2 by grind,show t^4= (-(s^4) : F) by grind]; grind
  have hs := Field.of_pow_eq_zero s 9 (by grind)
  exact ht (Field.of_pow_eq_zero t 4 (by grind))

private theorem noBaseQ (s t : F) (h : s ≠ 0 ∨ t ≠ 0) : Q s t ≠ ⟨0,0,0,0⟩ := by
  intro hz
  simp only [Q,fifth,Point.mk.injEq] at hz
  by_cases ht : t=0
  · subst t
    have := Field.of_pow_eq_zero s 5 (by grind)
    grind
  have z : t*((s^2+t^2)^2)=0 := by grind
  have e := Field.of_pow_eq_zero _ 2 ((Field.of_mul_eq_zero z).resolve_left ht)
  have et : t^4=s^4 := by rw [show t^4=(t^2)^2 by grind,show t^2= (-(s^2) : F) by grind]; grind
  have hs := Field.of_pow_eq_zero s 5 (by grind)
  exact ht (Field.of_pow_eq_zero t 2 (by grind))

theorem degrees : ImageClaim := by
  intro F _ _ sq
  exact ⟨⟨noBaseP, lowerP sq,upperP⟩, ⟨noBaseQ, lowerQ sq,upperQ⟩⟩
end Spectrum.Image
