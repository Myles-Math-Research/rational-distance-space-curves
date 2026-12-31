import Projection
import Conics
import BridgeClaims

namespace Spectrum
open Lean.Grind
set_option autoImplicit false

theorem atZero : LocalClaim := by
  intro F _ _ j hj
  obtain ⟨hy,iso,tan,good,k0,z,d,vz,vd,simple⟩ := hj
  unfold pairing at iso tan good
  unfold away at hy
  have yz : j.y.z=0 := by grind
  have yd : j.y.d=0 := by grind
  have zw : j.v.z=0 := by grind
  have bc : j.y.b*j.y.c=0 := by grind
  have split := Field.of_mul_eq_zero bc
  have cross : j.v.b*j.v.c=0 := by
    rcases split with hb|hc
    · have e : j.y.c*j.v.b=0 := by grind
      have := Field.of_mul_eq_zero e
      grind
    · have e : j.y.b*j.v.c=0 := by grind
      have := Field.of_mul_eq_zero e
      grind
  have nonzero : j.v.d ≠ 0 := by grind
  rw [vd] at nonzero
  obtain ⟨nx,ny⟩ := mixed F j.k j.kx j.ky j.kxy (by grind) nonzero
  refine ⟨simple ny,nx,ny,?_⟩
  unfold leftLine rightLine
  grind

theorem countRow : RowClaim := by
  intro F _ _ js e m good conjugate ne nm
  have eq : (js.map Jet.mult).sum = hits leftLine js + hits rightLine js := by
    clear conjugate ne nm
    induction js with
    | nil => rfl
    | cons j js ih =>
      have he := ih (fun x hx => good x (List.mem_cons_of_mem _ hx))
      obtain ⟨hj,_,_,hl⟩ := atZero F j (good j (by simp))
      simp only [hits,List.map_cons,List.sum_cons] at he ⊢
      rcases hl with ⟨l,r⟩|⟨r,l⟩
      · rw [if_pos l,if_neg r]; omega
      · rw [if_neg l,if_pos r]; omega
  omega

variable {F : Type} [Field F]

private theorem product (k : Scalars F) (l : List F)
    (s : ∀ x ∈ l, x ≠ 0 ∧ k.has (x*x)) (v : F → Int)
    (v1 : v 1=0) (add : ∀ a b, a ≠ 0 → b ≠ 0 → k.has a → k.has b → v (a*b)=v a+v b)
    (all : ∀ x ∈ l, v (x*x)=0) :
    l.prod ≠ 0 ∧ k.has (l.prod*l.prod) ∧ v (l.prod*l.prod)=0 := by
  induction l with
  | nil => exact ⟨Ne.symm Field.zero_ne_one, k.mul k.one k.one,by
                    rw [List.prod_nil, Semiring.mul_one, v1]⟩
  | cons x t ih =>
    obtain ⟨hn,hk,hv⟩ := ih (fun a ha => s a (List.mem_cons_of_mem _ ha))
      (fun a ha => all a (List.mem_cons_of_mem _ ha))
    obtain ⟨nx,bx⟩ := s x (by simp)
    have xx : x*x ≠ 0 := fun h => nx ((Field.of_mul_eq_zero h).resolve_left nx)
    have nn : t.prod*t.prod ≠ 0 := fun h => hn ((Field.of_mul_eq_zero h).resolve_left hn)
    rw [List.prod_cons,show x*t.prod*(x*t.prod)=x*x*(t.prod*t.prod) by grind]
    exact ⟨fun h => hn ((Field.of_mul_eq_zero h).resolve_left nx),k.mul bx hk,
      by rw [add _ _ xx nn bx hk,all x (by simp),hv]; rfl⟩

theorem distinctMarks : ParityClaim := by
  intro F _ k rs markedRs l sub ne
  obtain ⟨nd,s,marks⟩ := markedRs
  cases l with
  | nil => exact False.elim (ne rfl)
  | cons x t =>
    intro h
    have mem : x ∈ rs := sub.subset (by simp)
    have tail : ∀ a ∈ t, a ∈ rs := fun a ha => sub.subset (List.mem_cons_of_mem _ ha)
    obtain ⟨v,v1,vx,vt,add⟩ := marks x mem
    have out := (List.nodup_cons.mp (nd.sublist sub)).1
    have other : ∀ y ∈ t, v (y*y)=0 := by
      intro y hy
      exact vt y (tail y hy) (fun e => out (e ▸ hy))
    obtain ⟨nt,bt,zt⟩ := product k t (fun a ha => s a (tail a ha)) v v1 add other
    obtain ⟨nx,bx⟩ := s x mem
    have xx : x*x ≠ 0 := fun e => nx ((Field.of_mul_eq_zero e).resolve_left nx)
    have tt : t.prod*t.prod ≠ 0 := fun e => nt ((Field.of_mul_eq_zero e).resolve_left nt)
    rw [List.prod_cons] at h
    have xt : x*t.prod ≠ 0 := fun e => nt ((Field.of_mul_eq_zero e).resolve_left nx)
    have q := add _ _ xt xt h h
    rw [show x*t.prod*(x*t.prod)=x*x*(t.prod*t.prod) by grind,add _ _ xx tt bx bt,vx,zt] at q
    omega

theorem fromLocalData : BridgeClaim := by
  intro F _ _ js k rs e m D d onImage s good conj E M degree spanFive size marks
    fieldBound total arithmetic spec proj
  have row := countRow F js e m good conj E M
  have lowerE : 2 ≤ e := by omega
  have live : rs ≠ [] := by intro h; rw [h,List.length_nil] at size; omega
  have eq : m-e=rs.length := by omega
  rw [eq] at fieldBound
  have sq : ∀ x ∈ rs, k.has (x*x) := fun x hx => (marks.2.1 x hx).2
  have odd : oddMass s ≤ 4 := by
    by_cases pos : 0 < oddMass s
    · obtain ⟨g,eg,low⟩ := arithmetic pos
      omega
    · omega
  have exterior : ¬onImage → (∃ u ∈ s, 2 ≤ u.p) →
      mass Order.l s = e ∧ mass Order.r s = e ∧ separatedLines s := by
    intro no rep
    obtain ⟨a,b,hh⟩ := spec no rep
    refine ⟨a,b,?_⟩
    intro u hu
    obtain ⟨p,q,y,off,fl,fr⟩ := hh u hu
    refine ⟨p,q,?_⟩
    by_cases l : 0 < u.l
    · by_cases r : 0 < u.r
      · have ll := fl l
        have rr := fr r
        unfold leftLine at ll
        unfold rightLine at rr
        unfold away at off
        grind
      · omega
    · omega
  have one : onImage → d+1=D := by
    intro onP
    obtain ⟨i,j,r,h,_,_,_,_,lin,system⟩ := proj onP
    omega
  obtain ⟨onC,pair⟩ := reduceDegree F k rs e d D onImage s live size.symm sq
    (distinctMarks F k rs marks) fieldBound (by omega) total odd exterior one
  exact ⟨onC,by omega⟩

end Spectrum
