import ImageClaims

namespace Spectrum.Image
open Lean.Grind
set_option autoImplicit false
variable {F : Type} [Field F] [IsCharP F 0]

private theorem two (sq : ∀ x : F, ∃ y : F, y^2=x) (r : F) (hr : r ≠ 0) :
    ∃ a b, a^2 = r ∧ b^2 = r ∧ a ≠ b ∧ a ≠ 0 ∧ b ≠ 0 := by
  obtain ⟨a,ha⟩ := sq r
  exact ⟨a,-a,ha,by grind,by grind,by grind,by grind⟩

private theorem four (sq : ∀ x : F, ∃ y : F, y^2=x) (r : F) (hr : r ≠ 0) :
    ∃ l : List F, l.length = 4 ∧ l.Nodup ∧ ∀ x ∈ l, x^4=r := by
  obtain ⟨a,b,ha,hb,ab,na,nb⟩ := two sq r hr
  obtain ⟨x,y,hx,hy,xy,_,_⟩ := two sq a na
  obtain ⟨z,t,hz,ht,zt,_,_⟩ := two sq b nb
  refine ⟨[x,y,z,t],rfl,?_,?_⟩
  · simp only [List.nodup_cons, List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  · intro v hv
    have vx : x^4=r := by rw [show x^4=(x^2)^2 by grind,hx,ha]
    have vy : y^4=r := by rw [show y^4=(y^2)^2 by grind,hy,ha]
    have vz : z^4=r := by rw [show z^4=(z^2)^2 by grind,hz,hb]
    have vt : t^4=r := by rw [show t^4=(t^2)^2 by grind,ht,hb]
    simp at hv
    grind

def onP (x : F) := x=0 ∨ (x^4)^2-54*x^4+9=0
def onQ (x : F) := x=0 ∨ (x^2)^2=25

theorem samplesP (sq : ∀ x : F, ∃ y : F, y^2=x) :
    ∃ l : List F, l.length=9 ∧ l.Nodup ∧ ∀ x ∈ l, onP x := by
  obtain ⟨a,b,ha,hb,ab,_,_⟩ := two sq 720 (by grind)
  have nz : 27+a ≠ 0 := by grind
  have nw : 27+b ≠ 0 := by grind
  obtain ⟨l,hl,nl,pl⟩ := four sq (27+a) nz
  obtain ⟨t,ht,nt,pt⟩ := four sq (27+b) nw
  refine ⟨0::(l++t),by simp [hl,ht],?_,?_⟩
  · apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_append.mp h with h|h
      · have := pl 0 h; grind
      · have := pt 0 h; grind
    · refine List.nodup_append.mpr ⟨nl,nt,?_⟩
      intro x hx y hy
      have := pl x hx
      have := pt y hy
      grind
  · intro x hx
    rcases List.mem_cons.mp hx with h|h
    · exact Or.inl h
    right
    rcases List.mem_append.mp h with h|h
    · rw [pl x h]; grind
    · rw [pt x h]; grind

theorem samplesQ (sq : ∀ x : F, ∃ y : F, y^2=x) :
    ∃ l : List F, l.length=5 ∧ l.Nodup ∧ ∀ x ∈ l, onQ x := by
  obtain ⟨l,hl,nl,pl⟩ := four sq 25 (by grind)
  refine ⟨0::l,by simp [hl],List.nodup_cons.mpr ⟨?_,nl⟩,?_⟩
  · intro h; have := pl 0 h; grind
  · intro x hx
    rcases List.mem_cons.mp hx with h|h
    · exact Or.inl h
    · exact Or.inr (by rw [show (x^2)^2=x^4 by grind,pl x h])

def keyP (x : F) := x*(47-x^4)
def keyQ (x : F) := x*(4-x^2)

theorem lawP (x : F) (h : onP x) :
    (P x 1).x=0 ∧ (P x 1).w ≠ 0 ∧
    16*((P x 1).y+(P x 1).z)=keyP x*(P x 1).w := by
  simp only [P,ninth,keyP]
  rcases h with h|h
  · subst x; grind
  have hh : x^4+1 ≠ 0 := by grind
  have hn : (x^4+1)^2 ≠ 0 := fun e => hh (Field.of_pow_eq_zero _ _ e)
  exact ⟨by grind,by grind,by grind⟩

theorem lawQ (x : F) (h : onQ x) :
    (Q x 1).y=0 ∧ (Q x 1).w ≠ 0 ∧ 9*(Q x 1).z=keyQ x*(Q x 1).w := by
  simp only [Q,fifth,keyQ]
  rcases h with h|h
  · subst x; grind
  have hh : x^2+1 ≠ 0 := by grind
  have hn : (x^2+1)^2 ≠ 0 := fun e => hh (Field.of_pow_eq_zero _ _ e)
  exact ⟨by grind,by grind,by grind⟩

private theorem labelP (x : F) (h : (x^4)^2-54*x^4+9=0) :
    keyP x ≠ 0 ∧ (keyP x)^4 = 512*(1575-25*x^4) := by
  have law (r : F) (e : r^2-54*r+9=0) :
      r*(47-r)^4 = 512*(1575-25*r) := by grind
  have he : (keyP x)^4 = 512*(1575-25*x^4) := by
    rw [show (keyP x)^4=x^4*(47-x^4)^4 by unfold keyP; grind,law _ h]
  have hn (r : F) (e : r^2-54*r+9=0) : 512*(1575-25*r) ≠ 0 := by grind
  exact ⟨fun hz => hn _ h (by rw [← he,hz]; grind),he⟩

private theorem labelQ (x : F) (h : (x^2)^2=25) :
    keyQ x ≠ 0 ∧ (keyQ x)^2 = 41*x^2-200 := by
  have he : (keyQ x)^2 = 41*x^2-200 := by unfold keyQ; grind
  have hn (r : F) (e : r^2=25) : 41*r-200 ≠ 0 := by grind
  exact ⟨fun hz => hn _ h (by rw [← he,hz]; grind),he⟩

theorem keyPinj (x y : F) (hx : onP x) (hy : onP y) (eq : keyP x = keyP y) : x=y := by
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · rfl
  · exact False.elim ((labelP y hy).1 (by rw [← eq]; unfold keyP; grind))
  · exact False.elim ((labelP x hx).1 (by rw [eq]; unfold keyP; grind))
  obtain ⟨_,a⟩ := labelP x hx
  obtain ⟨_,b⟩ := labelP y hy
  have he : x^4=y^4 := by rw [eq,b] at a; grind
  have hn : 47-x^4 ≠ 0 := by grind
  unfold keyP at eq
  rw [← he] at eq
  have hz : (x-y)*(47-x^4)=0 := by grind
  have := (Field.of_mul_eq_zero hz).resolve_right hn
  grind

theorem keyQinj (x y : F) (hx : onQ x) (hy : onQ y) (eq : keyQ x = keyQ y) : x=y := by
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · rfl
  · exact False.elim ((labelQ y hy).1 (by rw [← eq]; unfold keyQ; grind))
  · exact False.elim ((labelQ x hx).1 (by rw [eq]; unfold keyQ; grind))
  obtain ⟨_,a⟩ := labelQ x hx
  obtain ⟨_,b⟩ := labelQ y hy
  have he : x^2=y^2 := by rw [eq,b] at a; grind
  have hn : 4-x^2 ≠ 0 := by grind
  unfold keyQ at eq
  rw [← he] at eq
  have hz : (x-y)*(4-x^2)=0 := by grind
  have := (Field.of_mul_eq_zero hz).resolve_right hn
  grind
end Spectrum.Image
