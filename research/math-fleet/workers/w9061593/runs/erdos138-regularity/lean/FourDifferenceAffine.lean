import Mathlib

namespace E138Regularity.Higher

/-- Two positive and two negative terms from one frequency fiber. -/
structure FiberQuad {G : Type*} (S : Set G) where
  a : S
  b : S
  c : S
  d : S

def FiberQuad.input {G : Type*} [AddCommGroup G] {S : Set G} (q : FiberQuad S) : G :=
  q.a.val + q.b.val - q.c.val - q.d.val

def FiberQuad.output {G H : Type*} [AddCommGroup H] {S : Set G}
    (q : FiberQuad S) (f : G → H) : H := f q.a + f q.b - f q.c - f q.d

private theorem six_term_fiber_law {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {S : Set G} {f : G → H} (law : IsAddFreimanHom 6 S Set.univ f)
    (a b c d e g h i j k l m : S)
    (bal : a.val+b.val+c.val+d.val+e.val+g.val=h.val+i.val+j.val+k.val+l.val+m.val) :
    f a+f b+f c+f d+f e+f g=f h+f i+f j+f k+f l+f m := by
  let X : Multiset S := a ::ₘ b ::ₘ c ::ₘ d ::ₘ e ::ₘ g ::ₘ 0
  let Y : Multiset S := h ::ₘ i ::ₘ j ::ₘ k ::ₘ l ::ₘ m ::ₘ 0
  have supported (T : Multiset S) : ∀ ⦃z:G⦄, z∈T.map Subtype.val → z∈S := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp hz
    exact w.property
  have respected := law.map_sum_eq_map_sum (supported X) (supported Y)
    (by simp [X]) (by simp [Y]) (by simpa [X,Y,add_assoc] using bal)
  simpa [X,Y,add_assoc] using respected

/-- A sixth-order fiber law already makes its quadruple-difference evaluator
additive on every triple of represented increments. -/
theorem quad_outputs_add {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {S : Set G} {f : G → H} (law : IsAddFreimanHom 6 S Set.univ f)
    (q r t : FiberQuad S) (h : q.input+r.input=t.input) :
    q.output f + r.output f = t.output f := by
  have balanced : q.a.val+q.b.val+r.a.val+r.b.val+t.c.val+t.d.val =
      q.c.val+q.d.val+r.c.val+r.d.val+t.a.val+t.b.val := by
    apply sub_eq_zero.mp
    calc
      _ = q.input+r.input-t.input := by dsimp [FiberQuad.input]; abel
      _ = 0 := sub_eq_zero.mpr h
  have kept := six_term_fiber_law law q.a q.b r.a r.b t.c t.d q.c q.d r.c r.d t.a t.b balanced
  apply sub_eq_zero.mp
  calc
    _ = (f q.a+f q.b+f r.a+f r.b+f t.c+f t.d) -
        (f q.c+f q.d+f r.c+f r.d+f t.a+f t.b) := by dsimp [FiberQuad.output]; abel
    _ = 0 := sub_eq_zero.mpr kept

theorem affine_extension_of_full_four_difference {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {S : Set G} {f : G → H} (law : IsAddFreimanHom 6 S Set.univ f)
    (full : ∀ x:G, ∃ q:FiberQuad S, q.input=x) :
    ∃ (L:G →+ H) (b:H), ∀ x∈S, f x=L x+b := by
  classical
  choose Q hQ using full
  let g (x:G) := (Q x).output f
  have add (x y:G) : g (x+y)=g x+g y :=
    (quad_outputs_add law (Q x) (Q y) (Q (x+y)) (by rw [hQ,hQ,hQ])).symm
  have hz := add 0 0
  rw [zero_add] at hz
  have zero : g 0=0 := by
    apply add_left_cancel (a:=g 0)
    simpa only [add_zero] using hz.symm
  let L : G →+ H := { toFun:=g, map_zero':=zero, map_add':=add }
  let o : S := (Q 0).a
  let z : FiberQuad S := ⟨o,o,o,o⟩
  refine ⟨L, f o-L o, ?_⟩
  intro x hx
  let w : FiberQuad S := ⟨⟨x,hx⟩,o,o,o⟩
  have inw : w.input=x-o.val := by dsimp [w,FiberQuad.input]; abel
  have inz : z.input=0 := by dsimp [z,FiberQuad.input]; abel
  have atx := quad_outputs_add law w z (Q (x-o.val)) (by rw [inw,inz,add_zero,hQ])
  have link : f x-f o=L (x-o.val) := by
    change f x-f o=(Q (x-o.val)).output f
    calc
      _ = w.output f+z.output f := by dsimp [w,z,FiberQuad.output]; abel
      _ = _ := atx
  rw [map_sub] at link
  calc
    f x = (f x-f o)+f o := by abel
    _ = L x+(f o-L o) := by rw [link]; abel

theorem affine_scalar_on_full_fiber {p : ℕ} [NeZero p] (S : Set (ZMod p))
    (f : ZMod p → ZMod p) (law : IsAddFreimanHom 6 S Set.univ f)
    (full : ∀ x:ZMod p, ∃ q:FiberQuad S, q.input=x) :
    ∃ a b : ZMod p, ∀ x∈S, f x=a*x+b := by
  obtain ⟨L,b,aff⟩ := affine_extension_of_full_four_difference law full
  refine ⟨L 1,b,?_⟩
  intro x hx
  have step : x.val • (1:ZMod p)=x := by simp [nsmul_eq_mul, ZMod.natCast_zmod_val]
  have image := congrArg L step
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val] at image
  rw [aff x hx, ←image, mul_comm x]

end E138Regularity.Higher
