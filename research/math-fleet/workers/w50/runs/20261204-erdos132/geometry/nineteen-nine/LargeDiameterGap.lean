import Mathlib

namespace Erdos132.LargeDiameterGap

open scoped Classical
abbrev Point := ℝ × ℝ

def sq (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def normSq (p : Point) : ℝ := p.1^2+p.2^2
def opp (p : Point) : Point := (-p.1,-p.2)

/-- A three-edge path of unit diameters with the remaining three lengths ≤ l. -/
theorem golden_path {x y z t l : ℝ} (hl : 0 ≤ l)
    (ab : x^2+y^2=1) (cd : (z-1)^2+t^2=1)
    (ac : (x-1)^2+y^2 ≤ l^2) (bd : z^2+t^2 ≤ l^2)
    (ad : (x-z)^2+(y-t)^2 ≤ l^2) : 1 ≤ l^2+l := by
  have h : x-z ≤ l := by
    by_contra! bad
    have f := mul_pos (show 0 < x-z-l by linarith) (show 0 < x-z+l by linarith)
    nlinarith [sq_nonneg (y-t)]
  nlinarith

private theorem cross_sum (u v a b : Point) :
    sq u a+sq u b+sq v a+sq v b=sq u v+sq a b+
    (u.1+v.1-a.1-b.1)^2+(u.2+v.2-a.2-b.2)^2 := by unfold sq; ring

theorem short_lens (u v a b : Point) (big : 3 < sq u v)
    (h : sq u a≤1 ∧ sq u b≤1 ∧ sq v a≤1 ∧ sq v b≤1) : sq a b < 1 := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  linarith [cross_sum u v a b,sq_nonneg (u.1+v.1-a.1-b.1),sq_nonneg (u.2+v.2-a.2-b.2)]

theorem equality_midpoint (u v a b : Point) (big : sq u v=3) (unit : sq a b=1)
    (h : sq u a≤1 ∧ sq u b≤1 ∧ sq v a≤1 ∧ sq v b≤1) :
    u.1+v.1=a.1+b.1 ∧ u.2+v.2=a.2+b.2 := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have agg := cross_sum u v a b
  have x := sq_nonneg (u.1+v.1-a.1-b.1)
  have y := sq_nonneg (u.2+v.2-a.2-b.2)
  have ex := sq_eq_zero_iff.mp (show (u.1+v.1-a.1-b.1)^2=0 by linarith)
  have ey := sq_eq_zero_iff.mp (show (u.2+v.2-a.2-b.2)^2=0 by linarith)
  exact ⟨by linarith,by linarith⟩

theorem unique_leaf (o u v p q : Point) (ou : sq o u=3) (ov : sq o v=3) (pq : sq p q=1)
    (hu : sq o p≤1 ∧ sq o q≤1 ∧ sq u p≤1 ∧ sq u q≤1)
    (hv : sq o p≤1 ∧ sq o q≤1 ∧ sq v p≤1 ∧ sq v q≤1) : u=v := by
  obtain ⟨ax,ay⟩ := equality_midpoint o u p q ou pq hu
  obtain ⟨bx,by'⟩ := equality_midpoint o v p q ov pq hv
  exact Prod.ext (by linarith) (by linarith)

theorem three_disk_box {x y h : ℝ} (hpos : 0 ≤ h) (height : 11/4 ≤ h^2)
    (left : (x+1/2)^2+y^2 ≤ 1) (right : (x-1/2)^2+y^2 ≤ 1)
    (top : x^2+(y-h)^2 ≤ 1) :
    -(3/10) < x ∧ x < 3/10 ∧ 13/20 < y ∧ y < 9/10 := by
  have low : 33/20 < h := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ 33/20-h by linarith) (show 0 ≤ 33/20+h by linarith)]
  have ylo : 13/20 < y := by nlinarith [sq_nonneg x, sq_nonneg (y-h+1)]
  have ysq := mul_pos (show 0 < y-13/20 by linarith) (show 0 < y+13/20 by linarith)
  exact ⟨by nlinarith [sq_nonneg (x+3/10)],by nlinarith [sq_nonneg (x-3/10)],ylo,
    by nlinarith [sq_nonneg x,sq_nonneg (y-9/10)]⟩

theorem antipodal_sum (w a : Point) :
    sq w a+sq w (opp a)=2*normSq w+2*normSq a := by unfold sq opp normSq; ring

theorem lens_spoke_identity (w a p : Point) (base : normSq a=3/4)
    (tips : normSq p=1/4) (own : sq w a=1) :
    sq w (opp a)=2*normSq w+1/2 ∧ sq w (opp a)=sq w p+sq w (opp p) := by
  constructor <;> linarith [antipodal_sum w a,antipodal_sum w p]

theorem small_pair (w z : Point) {R : ℝ} (wr : normSq w ≤ R)
    (zr : normSq z ≤ R) (small : R < 1/4) : sq w z < 2*R+1/2 := by
  unfold sq normSq at *
  nlinarith [sq_nonneg (w.1+z.1),sq_nonneg (w.2+z.2)]


theorem fiber_card (T : Finset Point) {a c d : ℝ} (ha : a ≠ 0)
    (h : ∀ w ∈ T, (w.1-a)^2+w.2^2=c ∧ (w.1+a)^2+w.2^2=d) : T.card ≤ 2 := by
  classical
  rcases T.eq_empty_or_nonempty with e | ⟨p,hp⟩
  · simp [e]
  obtain ⟨pc,pd⟩ := h p hp
  have sub : T ⊆ {p,(p.1,-p.2)} := by
    intro w hw
    obtain ⟨wc,wd⟩ := h w hw
    have f : (w.1-p.1)*(4*a)=0 := by nlinarith
    have x : w.1=p.1 := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (mul_ne_zero (by norm_num) ha))
    rw [x] at wc
    have ys : (w.2-p.2)*(w.2+p.2)=0 := by nlinarith
    rcases mul_eq_zero.mp ys with y | y
    · exact Finset.mem_insert.mpr (Or.inl (Prod.ext x (sub_eq_zero.mp y)))
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_singleton.mpr (Prod.ext x (by change w.2 = -p.2; linarith))
  have card := Finset.card_le_card sub
  have cap := Finset.card_insert_le p ({(p.1,-p.2)} : Finset Point)
  simpa using card.trans cap

theorem extremal_four_spokes (T : Finset Point) (active : T.Nonempty) (a : ℝ)
    (base : a^2=3/4) (p : Point) (tips : normSq p=1/4)
    (both : ∀ w ∈ T, 0 < sq w p ∧ 0 < sq w (opp p))
    (arcs : ∀ w ∈ T, (sq w (a,0)=1 ∧ sq w (-a,0)<1) ∨
                       (sq w (-a,0)=1 ∧ sq w (a,0)<1)) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧
      (∃ w ∈ T, sq w (a,0)=r ∨ sq w (-a,0)=r) ∧
      (∀ w ∈ T, sq w p<r ∧ sq w (opp p)<r) ∧
      (∀ w ∈ T, ∀ z ∈ T, sq w z<r) ∧
      (T.filter (fun w => sq w (a,0)=r)).card+
        (T.filter (fun w => sq w (-a,0)=r)).card ≤ 4 := by
  classical
  let V := T.image normSq
  have ne : V.Nonempty := active.image normSq
  let R := V.max' ne
  have maxR : R ∈ V := V.max'_mem ne
  obtain ⟨w0,hw0,he⟩ := Finset.mem_image.mp maxR
  have upper (w : Point) (hw : w ∈ T) : normSq w ≤ R :=
    V.le_max' _ (Finset.mem_image_of_mem normSq hw)
  let f (w : Point) := 2*normSq w+1/2
  have sum (w : Point) : sq w (a,0)+sq w (-a,0)=f w+1 := by
    have h := antipodal_sum w (a,0)
    have v : normSq (a,0)=3/4 := by simpa [normSq] using base
    have o : opp (a,0)=(-a,0) := by simp [opp]
    rw [v,o] at h
    dsimp [f]
    linarith
  have spoke (w : Point) (hw : w ∈ T) :
      (sq w (a,0)=f w ∨ sq w (-a,0)=f w) ∧ f w<1 := by
    have h := sum w
    rcases arcs w hw with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨Or.inr (by linarith),by linarith⟩
    · exact ⟨Or.inl (by linarith),by linarith⟩
  let r := f w0
  have eqR : r=2*R+1/2 := by dsimp [r,f]; rw [he]
  have upr (w : Point) (hw : w∈T) : f w≤r := by
    dsimp only [f]
    linarith [upper w hw,eqR]
  have rlt : r<1 := (spoke w0 hw0).2
  have rpos : 0<r := by dsimp [r,f,normSq]; nlinarith [sq_nonneg w0.1,sq_nonneg w0.2]
  have apos : a≠0 := by intro h; rw [h] at base; norm_num at base
  refine ⟨r,rpos,rlt,⟨w0,hw0,(spoke w0 hw0).1⟩,?_,?_,?_⟩
  · intro w hw
    have h := antipodal_sum w p
    rw [tips] at h
    obtain ⟨hp,hq⟩ := both w hw
    have le := upr w hw
    dsimp [f] at le
    exact ⟨by linarith,by linarith⟩
  · intro w hw z hz
    rw [eqR]
    exact small_pair w z (upper w hw) (upper z hz) (by linarith [eqR,rlt])
  · let U := T.filter (fun w => sq w (a,0)=r)
    let W := T.filter (fun w => sq w (-a,0)=r)
    have cu : U.card≤2 := by
      apply fiber_card (c:=r) (d:=1) U apos
      intro w hw
      obtain ⟨ht,hr⟩ := Finset.mem_filter.mp hw
      have hz : sq w (-a,0)=1 := by
        rcases arcs w ht with ⟨h1,_⟩ | ⟨h1,_⟩
        · exfalso; linarith
        · exact h1
      exact ⟨by simpa [sq] using hr,by simpa [sq,sub_neg_eq_add] using hz⟩
    have cw : W.card≤2 := by
      apply fiber_card (c:=1) (d:=r) W apos
      intro w hw
      obtain ⟨ht,hr⟩ := Finset.mem_filter.mp hw
      have hz : sq w (a,0)=1 := by
        rcases arcs w ht with ⟨h1,_⟩ | ⟨h1,_⟩
        · exact h1
        · exfalso; linarith
      exact ⟨by simpa [sq] using hz,by simpa [sq,sub_neg_eq_add] using hr⟩
    change U.card+W.card≤4
    omega


def spokePairs (a : Point) (S : Finset Point) : Finset (Point × Point) :=
  ({a} : Finset Point).product S ∪ S.product {a}

private theorem spoke_mem {a x y : Point} {S : Finset Point} :
    (x,y) ∈ spokePairs a S ↔ (x=a ∧ y∈S) ∨ (x∈S ∧ y=a) := by simp [spokePairs]

private theorem spoke_card (a : Point) (S : Finset Point) :
    (spokePairs a S).card ≤ S.card+S.card := by
  simpa [spokePairs] using Finset.card_union_le (({a} : Finset Point).product S) (S.product {a})

private theorem sq_comm (x y : Point) : sq x y=sq y x := by unfold sq; ring

def fourSites (a : ℝ) : Finset Point := {(a,0),(-a,0),(0,(1:ℝ)/2),(0,-((1:ℝ)/2))}

private theorem old_colors (a : ℝ) (ha : a^2=3/4) {x y : Point}
    (hx : x∈fourSites a) (hy : y∈fourSites a) :
    sq x y=0 ∨ sq x y=1 ∨ sq x y=3 := by
  simp only [fourSites,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    first | left; dsimp [sq] <;> nlinarith | right; left; dsimp [sq] <;> nlinarith |
      right; right; dsimp [sq]; nlinarith

/-- The normalized equality lens, with actual unordered pair multiplicity. -/
theorem tight_lens_rare (T : Finset Point) (active : T.Nonempty) (a : ℝ) (base : a^2=3/4)
    (both : ∀ w ∈ T, 0 < sq w (0,1/2) ∧ 0 < sq w (0,-(1/2)))
    (arcs : ∀ w ∈ T, (sq w (a,0)=1 ∧ sq w (-a,0)<1) ∨
                      (sq w (-a,0)=1 ∧ sq w (a,0)<1)) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ (∃ w ∈ T, sq w (a,0)=r ∨ sq w (-a,0)=r) ∧
      ((T ∪ fourSites a).offDiag.filter (fun e => sq e.1 e.2=r)).card / 2 ≤ 4 := by
  classical
  have pn : normSq ((0,1/2) : Point)=1/4 := by norm_num [normSq]
  have oq : opp ((0,1/2) : Point)=(0,-(1/2)) := by norm_num [opp]
  have hp : ∀ w ∈ T, 0 < sq w (0,1/2) ∧ 0 < sq w (opp (0,1/2)) := by simpa [oq] using both
  obtain ⟨r,rp,rl,wit,short,inner,cap⟩ := extremal_four_spokes T active a base (0,1/2) pn hp arcs
  simp only [oq] at short
  refine ⟨r,rp,rl,wit,?_⟩
  let U := T.filter (fun w => sq w (a,0)=r)
  let V := T.filter (fun w => sq w (-a,0)=r)
  let M := spokePairs (a,0) U ∪ spokePairs (-a,0) V
  have mixed {x y : Point} (hx : x∈T) (hy : y∈fourSites a) (hit : sq x y=r) : (x,y)∈M := by
    simp only [fourSites,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact Finset.mem_union_left _ (spoke_mem.mpr (Or.inr ⟨Finset.mem_filter.mpr ⟨hx,hit⟩,rfl⟩))
    · exact Finset.mem_union_right _ (spoke_mem.mpr (Or.inr ⟨Finset.mem_filter.mpr ⟨hx,hit⟩,rfl⟩))
    · exfalso; linarith [(short x hx).1]
    · exfalso; linarith [(short x hx).2]
  have reversePair {x y : Point} (xy : (x,y)∈M) : (y,x)∈M := by
    change (x,y) ∈ spokePairs (a,0) U ∪ spokePairs (-a,0) V at xy
    change (y,x) ∈ spokePairs (a,0) U ∪ spokePairs (-a,0) V
    simp only [Finset.mem_union,spoke_mem] at xy ⊢
    tauto
  have sub : (T ∪ fourSites a).offDiag.filter (fun e => sq e.1 e.2=r) ⊆ M := by
    rintro ⟨x,y⟩ h
    obtain ⟨hm,hxy⟩ := Finset.mem_filter.mp h
    obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hm
    rcases Finset.mem_union.mp hx with xt|xe <;> rcases Finset.mem_union.mp hy with yt|ye
    · exfalso; linarith [inner x xt y yt]
    · exact mixed xt ye hxy
    · exact reversePair (mixed yt xe ((sq_comm y x).trans hxy))
    · exfalso
      rcases old_colors a base xe ye with h0|h1|h3 <;> linarith
  have count := Finset.card_le_card sub
  have bound : M.card ≤ (spokePairs (a,0) U).card+(spokePairs (-a,0) V).card := Finset.card_union_le _ _
  have cu := spoke_card (a,0) U
  have cv := spoke_card (-a,0) V
  change U.card+V.card≤4 at cap
  omega

#print axioms golden_path
#print axioms short_lens
#print axioms equality_midpoint
#print axioms unique_leaf
#print axioms three_disk_box
#print axioms antipodal_sum
#print axioms lens_spoke_identity
#print axioms small_pair
#print axioms fiber_card
#print axioms extremal_four_spokes
#print axioms tight_lens_rare
end Erdos132.LargeDiameterGap
