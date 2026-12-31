import Tower

namespace Spectrum
set_option autoImplicit false

private theorem lower (s : List Order) (h : separatedLines s) :
    2 * mass Order.l s + 2 * mass Order.r s ≤ mass Order.p s := by
  induction s with
  | nil => simp [mass]
  | cons u s ih =>
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hl,hr,disj⟩ := h u (by simp)
    simp only [mass,List.map_cons,List.sum_cons] at *
    omega

private theorem simple (s : List Order) (h : ¬ ∃ u ∈ s, 2 ≤ u.p) :
    oddMass s = mass Order.p s := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    have hs := ih (fun ⟨x,hx,hp⟩ => h ⟨x,List.mem_cons_of_mem _ hx,hp⟩)
    have hu : ¬ 2 ≤ u.p := fun hp => h ⟨u,by simp,hp⟩
    simp only [oddMass,mass,List.map_cons,List.sum_cons] at *
    omega

theorem externalPole : ExteriorClaim := by
  intro e s lowerE row multiple
  by_cases h : ∃ u ∈ s, 2 ≤ u.p
  · obtain ⟨hl,hr,lines⟩ := multiple h
    have := lower s lines
    omega
  · rw [simple s h]
    omega

theorem reduceDegree : ReductionClaim := by
  intro F _ _ k rs e d D onCurve s live card sq sep deg row total odd specialization drop
  have possible := pencil F k rs live sq sep deg
  have onImage : onCurve := by
    apply Classical.byContradiction
    intro outside
    have many := externalPole e s (by omega) (by omega) (specialization outside)
    omega
  have := drop onImage
  exact ⟨onImage,by omega⟩

/-- Omitting disjointness allows the first forbidden case with a common support. -/
theorem collision :
    ∃ s : List Order, mass Order.p s = 6 ∧ mass Order.l s = 2 ∧ mass Order.r s = 2 ∧
    oddMass s = 0 ∧ (∀ u ∈ s, 2*u.l ≤ u.p ∧ 2*u.r ≤ u.p) ∧ ¬ separatedLines s := by
  refine ⟨[⟨4,2,2⟩,⟨2,0,0⟩],rfl,rfl,rfl,rfl,?_,?_⟩
  · simp
  · intro h
    have := h ⟨4,2,2⟩ (by simp)
    simp at this
end Spectrum
