import EndClaims
import Models
import ImageDegree

namespace Spectrum
open Lean.Grind
open Image
set_option autoImplicit false

theorem lineFactor : PencilFactor := by
  intro F _ A r s u v
  exact ⟨u*r^2+v*s^2,by grind⟩

theorem fullRank : SpanClaim := by
  intro e m r i t b f casesE em _ _ _ _ _ q
  rcases casesE with rfl|rfl <;> simp at q <;> omega

theorem gram : GramClaim := by
  intro F _ x y z X Y Z
  grind

theorem moving : MovingClaim := by
  intro d g c _ _ _
  omega

private theorem nonneg (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · exact Rat.pow_nonneg h
  · have hn : 0 ≤ -x := by grind
    rw [show x^2=(-x)^2 by grind]
    exact Rat.pow_nonneg hn

private theorem nz {x y : Rat} (a : x ≠ 0) (b : y ≠ 0) : x*y ≠ 0 :=
  fun h => b ((Rat.mul_eq_zero.mp h).resolve_left a)

private theorem nzsq {x : Rat} (a : x ≠ 0) : x^2 ≠ 0 := by
  rw [show x^2=x*x by grind]
  exact nz a a

private theorem cancel {x y w : Rat} (hw : w ≠ 0) (e : x*w=y*w) : x=y := by
  rw [← Rat.mul_div_cancel (a:=x) hw, ← Rat.mul_div_cancel (a:=y) hw, e]

private theorem clearDiff (x y a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    (x/a-y/b)^2*(a*b)^2 = (x*b-y*a)^2 := by
  rw [show (x/a-y/b)^2*(a*b)^2 = ((x/a*a)*b-(y/b*b)*a)^2 by grind,
      Rat.div_mul_cancel ha,Rat.div_mul_cancel hb]

set_option maxHeartbeats 2000000 in
private theorem obtainSquare (p q : Point Rat) (n m l h : Rat)
    (ne : p.w ≠ 0) (nf : q.w ≠ 0) (hh : p.w*q.w=h^2)
    (a : p.x^2+p.y^2+p.z^2=p.w*n) (b : q.x^2+q.y^2+q.z^2=q.w*m)
    (e : n*q.w+p.w*m-2*(p.x*q.x+p.y*q.y+p.z*q.z)=l^2) :
    distance2 (affine p) (affine q)=(l/h)^2 := by
  have hsq : h^2 ≠ 0 := hh ▸ nz ne nf
  have hn : h ≠ 0 := by intro he; apply hsq; rw [he]; grind
  apply cancel (nzsq (nz ne nf))
  simp only [distance2,affine]
  rw [show ∀ a b c w : Rat, (a+b+c)*w=a*w+b*w+c*w by intros; grind,
      clearDiff _ _ _ _ ne nf,clearDiff _ _ _ _ ne nf,clearDiff _ _ _ _ ne nf]
  calc
    _ = (n*q.w+p.w*m-2*(p.x*q.x+p.y*q.y+p.z*q.z))*(p.w*q.w) := by grind
    _ = (l/h)^2*(p.w*q.w)^2 := by
      rw [e,hh]
      have := Rat.div_mul_cancel (a:=l) hn
      grind

private theorem positiveWitness {d h l x y : Rat} (hh : h ≠ 0) (el : l=0 → x=y)
    (e : d=(l/h)^2) : ∃ r : Rat, 0 ≤ r ∧ d=r^2 ∧ (r=0 → x=y) := by
  have hz : l/h=0 → x=y := by
    intro eq
    apply el
    have := Rat.div_mul_cancel (a:=l) hh
    grind
  by_cases hp : 0 ≤ l/h
  · exact ⟨_,hp,e,hz⟩
  · exact ⟨-(l/h),by grind,by grind,by grind⟩

private theorem n9 (x : Rat) : (P x 1).w ≠ 0 := by
  have hx : 0 ≤ x^4 := by rw [show x^4=(x^2)^2 by grind]; exact nonneg _
  have hn := nzsq (show 1+x^4 ≠ 0 by grind)
  simp only [P,ninth]; grind

private theorem n5 (x : Rat) : (Q x 1).w ≠ 0 := by
  have hx := nonneg x
  have hn := nzsq (show 1+x^2 ≠ 0 by grind)
  simp only [Q,fifth]; grind

private theorem chord9 (x y : Rat) :
    ∃ r : Rat, 0 ≤ r ∧ distance2 (affine (P x 1)) (affine (P y 1))=r^2 ∧ (r=0 → x=y) := by
  let h := 9*(1+x^4)*(1+y^4)
  let H := (x^2+4*x*y+y^2)^2+(3+x^2*y^2)^2
  have hh : (P x 1).w*(P y 1).w=h^2 := by simp only [P,ninth,h]; grind
  have hn : h ≠ 0 := by
    intro hz; apply nz (n9 x) (n9 y); rw [hh,hz]; grind
  have a := (noBaseAndNorm Rat x).2.2.2.2.1
  have b := (noBaseAndNorm Rat y).2.2.2.2.1
  have e := (polarSquares Rat x y).1
  have nzH : H ≠ 0 := by
    have := Rat.mul_nonneg (nonneg x) (nonneg y)
    have pos : 0 < (3+x^2*y^2)^2 := Rat.pow_pos (by grind)
    have := nonneg (x^2+4*x*y+y^2)
    unfold H
    grind
  apply positiveWitness hn _ (obtainSquare _ _ (ninth x 1).2.2.2.2
    (ninth y 1).2.2.2.2 (3*(x-y)*H) h (n9 x) (n9 y) hh a b e)
  intro hz
  have := (Rat.mul_eq_zero.mp hz).resolve_right nzH
  grind

private theorem chord5 (x y : Rat) :
    ∃ r : Rat, 0 ≤ r ∧ distance2 (affine (Q x 1)) (affine (Q y 1))=r^2 ∧ (r=0 → x=y) := by
  let h := 25*(1+x^2)*(1+y^2)
  let H := x^2*y^2+x^2+8*x*y+y^2+25
  have hh : (Q x 1).w*(Q y 1).w=h^2 := by simp only [Q,fifth,h]; grind
  have hn : h ≠ 0 := by
    intro hz; apply nz (n5 x) (n5 y); rw [hh,hz]; grind
  have a := (noBaseAndNorm Rat x).2.2.2.2.2
  have b := (noBaseAndNorm Rat y).2.2.2.2.2
  have e := (polarSquares Rat x y).2
  have nzH : H ≠ 0 := by
    have t := nonneg (x*y+5)
    have s := nonneg (x-y)
    have he : H=(x*y+5)^2+(x-y)^2 := by unfold H; grind
    intro hz
    have p := Field.of_pow_eq_zero (x-y) 2 (by grind)
    have q := Field.of_pow_eq_zero (x*y+5) 2 (by grind)
    have := nonneg x
    grind
  apply positiveWitness hn _ (obtainSquare _ _ (fifth x 1).2.2.2.2
    (fifth y 1).2.2.2.2 (5*(x-y)*H) h (n5 x) (n5 y) hh a b e)
  intro hz
  have := (Rat.mul_eq_zero.mp hz).resolve_right nzH
  grind

private theorem inj (f : Rat → Rat × Rat × Rat)
    (h : ∀ x y, ∃ r : Rat, 0 ≤ r ∧ distance2 (f x) (f y)=r^2 ∧ (r=0 → x=y)) :
    ∀ x y, f x=f y → x=y := by
  intro x y he
  obtain ⟨r,_,h1,h2⟩ := h x y
  rw [he] at h1
  apply h2
  apply Field.of_pow_eq_zero r 2
  rw [← h1]
  unfold distance2
  grind

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem models : BothModels := by
  refine ⟨⟨n9,chord9,inj _ chord9,?_⟩,⟨n5,chord5,inj _ chord5,?_⟩,Image.degrees⟩
  · decide +kernel
  · decide +kernel
end Spectrum
