import Claims

/-! A quadratic tower from scratch. No finite-extension or algebraic-geometry
    library is imported. The dimension estimate uses the definition in Claims. -/
namespace Spectrum
open Lean.Grind
set_option autoImplicit false
variable {F : Type} [Field F] [IsCharP F 0]

private theorem unique (k : Scalars F) {r a b : F} (out : ¬ k.has r)
    (ha : k.has a) (hb : k.has b) (h : a+b*r=0) : a=0 ∧ b=0 := by
  by_cases hz : b=0
  · exact ⟨by grind, hz⟩
  have t := Field.mul_inv_cancel hz
  have eq : r = (-a)*b⁻¹ := by grind
  exact False.elim (out (eq.symm ▸ k.mul (k.neg ha) (k.inv hb)))

private def adjoin (k : Scalars F) (r : F) (hr : k.has (r*r)) (out : ¬ k.has r) :
    Scalars F where
  has x := ∃ a b, k.has a ∧ k.has b ∧ x=a+b*r
  zero := ⟨0,0,k.zero,k.zero, by grind⟩
  one := ⟨1,0,k.one,k.zero, by grind⟩
  add := by
    rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    exact ⟨a+c,b+d,k.add ha hc,k.add hb hd,by grind⟩
  neg := by
    rintro _ ⟨a,b,ha,hb,rfl⟩
    exact ⟨-a,-b,k.neg ha,k.neg hb,by grind⟩
  mul := by
    rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    exact ⟨a*c+b*d*(r*r), a*d+b*c,k.add (k.mul ha hc) (k.mul (k.mul hb hd) hr),
      k.add (k.mul ha hd) (k.mul hb hc), by grind⟩
  inv := by
    rintro _ ⟨a,b,ha,hb,rfl⟩
    by_cases hx : a+b*r=0
    · exact ⟨0,0,k.zero,k.zero, by rw [hx,Field.inv_zero]; grind⟩
    let u := a*a + -(b*b*(r*r))
    have hu : k.has u := k.add (k.mul ha ha) (k.neg (k.mul (k.mul hb hb) hr))
    have ne : u ≠ 0 := by
      intro hz
      have hprod : (a + -b*r)*(a+b*r) = 0 := by unfold u at hz; grind
      have hconj := (Field.of_mul_eq_zero hprod).resolve_right hx
      obtain ⟨h1,h2⟩ := unique k out ha (k.neg hb) hconj
      grind
    refine ⟨a*u⁻¹, -b*u⁻¹, k.mul ha (k.inv hu), k.mul (k.neg hb) (k.inv hu), ?_⟩
    symm
    apply Field.eq_inv_of_mul_eq_one
    have hu' := Field.mul_inv_cancel ne
    unfold u at *
    grind

private theorem incl (k : Scalars F) {r x : F} (hr : k.has (r*r)) (out : ¬ k.has r)
    (hx : k.has x) : (adjoin k r hr out).has x := ⟨x,0,hx,k.zero,by grind⟩

omit [IsCharP F 0] in
private theorem squareProd (k : Scalars F) (l : List F)
    (sq : ∀ x ∈ l, k.has (x*x)) : k.has (l.prod*l.prod) := by
  induction l with
  | nil => exact k.mul k.one k.one
  | cons a t ih =>
    have h := k.mul (sq a (by simp)) (ih (fun x hx => sq x (by simp [hx])))
    rw [List.prod_cons,show a*t.prod*(a*t.prod)=(a*a)*(t.prod*t.prod) by grind]
    exact h

private theorem transfer (k : Scalars F) (r : F) (t : List F)
    (hr : k.has (r*r)) (out : ¬ k.has r) (sq : ∀ x ∈ t, k.has (x*x))
    (sep : separated k (r::t)) : separated (adjoin k r hr out) t := by
  intro l sub ne h
  obtain ⟨a,b,ha,hb,eq⟩ := h
  have hsq := squareProd k l (fun x hx => sq x (sub.subset hx))
  have zero : (a*a+b*b*(r*r) + -(l.prod*l.prod)) + (a*b+a*b)*r = 0 := by grind
  have hz := (unique k out
    (k.add (k.add (k.mul ha ha) (k.mul (k.mul hb hb) hr)) (k.neg hsq))
    (k.add (k.mul ha hb) (k.mul ha hb)) zero).2
  have hab : a*b=0 := by grind
  rcases Field.of_mul_eq_zero hab with h1|h2
  · apply sep (r::l) (sub.cons_cons r) (by simp)
    rw [List.prod_cons, show r*l.prod = b*(r*r) by grind]
    exact k.mul hb hr
  · apply sep l (sub.cons r) ne
    rw [show l.prod = a by grind]
    exact ha

private def expand (r : F) : List F → List F
  | [] => []
  | x::t => x :: (r*x) :: expand r t

omit [IsCharP F 0] in
private theorem count (r : F) (l : List F) : (expand r l).length = l.length * 2 := by
  induction l <;> simp_all [expand,Nat.add_mul]

private theorem foldSpan (k : Scalars F) (r : F) (hr : k.has (r*r)) (out : ¬ k.has r)
    (l : List F) (z : F) (h : span k (expand r l) z) :
    span (adjoin k r hr out) l z := by
  induction l generalizing z with
  | nil => exact h
  | cons x t ih =>
    obtain ⟨a,_,ha,⟨b,w,hb,hw,eqb⟩,eqa⟩ := h
    exact ⟨a+b*r,w,⟨a,b,ha,hb,rfl⟩,ih w hw,by grind⟩

private theorem unfoldFree (k : Scalars F) (r : F) (hr : k.has (r*r)) (out : ¬ k.has r)
    (l : List F) (h : free (adjoin k r hr out) l) : free k (expand r l) := by
  induction l with
  | nil => trivial
  | cons x t ih =>
    obtain ⟨ht,hi⟩ := h
    refine ⟨⟨ih ht, ?_⟩, ?_⟩
    · intro b w hb hw hw0
      have e := hi (0+b*r) w ⟨0,b,k.zero,hb,rfl⟩ (foldSpan k r hr out t w hw) (by grind)
      exact (unique k out k.zero hb e).2
    · rintro a z ha ⟨b,w,hb,hw,eq⟩ hz
      have e := hi (a+b*r) w ⟨a,b,ha,hb,rfl⟩ (foldSpan k r hr out t w hw) (by grind)
      exact (unique k out ha hb e).1

theorem tower : TowerClaim := by
  intro F _ _ k rs sq sep
  induction rs generalizing k with
  | nil =>
    refine ⟨[1], ⟨True.intro, ?_⟩, rfl⟩
    intro a t _ ht h
    change t = 0 at ht
    grind
  | cons r t ih =>
    have hr := sq r (by simp)
    have out : ¬ k.has r := by
      have h := sep [r] (List.Sublist.cons_cons r (List.nil_sublist _)) (by simp)
      rw [List.prod_cons, List.prod_nil, Semiring.mul_one] at h
      exact h
    have st : ∀ x ∈ t, k.has (x*x) := fun x hx => sq x (by simp [hx])
    obtain ⟨vs,freeVs,n⟩ := ih (adjoin k r hr out)
      (fun x hx => incl k hr out (st x hx)) (transfer k r t hr out st sep)
    exact ⟨expand r vs, unfoldFree k r hr out vs freeVs, by rw [count,n,List.length_cons,Nat.pow_succ]⟩

private theorem grow (n : Nat) (lo : 3 ≤ n) : 2*n < 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · have := ih h
      rw [Nat.pow_succ]
      omega
    · have hn : n=2 := by omega
      rw [hn]; decide

theorem pencil : PencilClaim := by
  intro F _ _ k rs ne sq sep deg
  obtain ⟨vs,fv,hv⟩ := tower F k rs sq sep
  have bd := deg vs fv
  have small : ¬ 3 ≤ rs.length := fun h => by have := grow rs.length h; omega
  have pos : rs.length ≠ 0 := fun h => ne (List.length_eq_zero_iff.mp h)
  omega
end Spectrum
