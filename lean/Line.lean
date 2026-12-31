import LineClaims

namespace Spectrum
open Lean.Grind
set_option autoImplicit false

theorem sameCircle : SameClaim := by
  intro F _ _ k x y t hx hy a b
  obtain ⟨u,v,miss,_⟩ := hx
  obtain ⟨r,s,_,_⟩ := hy
  have out := miss t a
  unfold support at a b
  by_cases eq : x.foot=y.foot
  · cases x
    cases y
    grind
  have nz : (1+1)*(x.foot + -y.foot) ≠ 0 := by grind
  have hinv := Field.mul_inv_cancel nz
  have h := k.mul (k.add (k.add (k.mul u u) v) (k.neg (k.add (k.mul r r) s)))
    (k.inv (k.mul (k.add k.one k.one) (k.add u (k.neg r))))
  have rel : x.foot*x.foot+x.radiusSq + -(y.foot*y.foot+y.radiusSq) =
      t*((1+1)*(x.foot + -y.foot)) := by grind
  rw [rel, Semiring.mul_assoc,hinv,Semiring.mul_one] at h
  exact False.elim (out h)

private theorem six {F : Type} [Field F] {x y z : CircleData F}
    (a b c d e f : F)
    (ab : a≠b) (cd : c≠d) (ef : e≠f)
    (xa : support x a) (xb : support x b) (yc : support y c)
    (yd : support y d) (ze : support z e) (zf : support z f)
    (xy : ∀ t, support x t → support y t → False)
    (xz : ∀ t, support x t → support z t → False)
    (yz : ∀ t, support y t → support z t → False) :
    [a,b,c,d,e,f].Nodup ∧ ∀ t ∈ [a,b,c,d,e,f], single x y z t := by
  constructor
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind (splits := 25)
  · simp only [List.mem_cons,List.not_mem_nil,single]
    grind

theorem lineCover : CoverClaim := by
  intro F _ _ k S h budget
  by_cases first : ∃ x, S x
  · obtain ⟨x,hx⟩ := first
    by_cases second : ∃ y, S y ∧ x≠y
    · obtain ⟨y,hy,neq⟩ := second
      refine ⟨x,y,?_⟩
      intro z hz
      by_cases zx : z=x
      · exact Or.inl zx
      by_cases zy : z=y
      · exact Or.inr zy
      obtain ⟨a,b,xa,xb,ab⟩ := (h x hx).2.2.2
      obtain ⟨c,d,yc,yd,cd⟩ := (h y hy).2.2.2
      obtain ⟨e,f,ze,zf,ef⟩ := (h z hz).2.2.2
      obtain ⟨nd,cover⟩ := six a b c d e f ab cd ef xa xb yc yd ze zf
        (fun t i j => neq (sameCircle F k x y t (h x hx) (h y hy) i j))
        (fun t i j => zx (sameCircle F k z x t (h z hz) (h x hx) j i))
        (fun t i j => zy (sameCircle F k z y t (h z hz) (h y hy) j i))
      have bad := budget x y z hx hy hz _ nd cover
      simp at bad
    · exact ⟨x,x,fun y hy => Or.inl (by grind)⟩
  · exact ⟨⟨0,0⟩,⟨0,0⟩,fun x hx => False.elim (first ⟨x,hx⟩)⟩
end Spectrum
