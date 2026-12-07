import OMAReductions.R_erdos_132_R3_H2_R1

-- Credit: @tharunekam
-- Erdős 132, reduction R3.H2.R1, hypothesis H3.

namespace PinnedPencils

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem pencil_dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private noncomputable def along (o b x : Plane) : ℝ :=
  (b 0-o 0)*(x 0-o 0)+(b 1-o 1)*(x 1-o 1)

private noncomputable def turn (o b x : Plane) : ℝ :=
  (b 0-o 0)*(x 1-o 1)-(b 1-o 1)*(x 0-o 0)

/-- The slope in the frame whose positive horizontal ray is the lens axis. -/
noncomputable def angleKey (o b x : Plane) : ℝ := turn o b x / along o b x

private theorem along_pos {o b x : Plane} (hx : x ≠ o)
    (lens : dist b x ≤ dist o b) : 0 < along o b x := by
  have polarization :
      2*along o b x = dist o b ^ 2 + dist o x ^ 2 - dist b x ^ 2 := by
    simp only [along,pencil_dist_sq]
    ring
  have bound : dist b x ^ 2 ≤ dist o b ^ 2 := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr lens
  have positive := pow_pos (dist_pos.mpr (Ne.symm hx)) 2
  linarith only [polarization,bound,positive]

private theorem axis_pos {o b x : Plane} (hx : x ≠ o)
    (lens : dist b x ≤ dist o b) : 0 < dist o b := by
  linarith only [dist_triangle o b x, dist_pos.mpr (Ne.symm hx), lens]

private theorem turn_flip (o x y : Plane) : turn o x y = -turn o y x := by
  unfold turn
  ring

private theorem key_order {o b x y : Plane} (hx : x ≠ o) (hy : y ≠ o)
    (lx : dist b x ≤ dist o b) (ly : dist b y ≤ dist o b) :
    (angleKey o b x < angleKey o b y ↔ 0 < turn o x y) ∧
    (angleKey o b x ≤ angleKey o b y ↔ 0 ≤ turn o x y) := by
  have px := along_pos hx lx
  have py := along_pos hy ly
  have pa := pow_pos (axis_pos hx lx) 2
  have jac : dist o b ^ 2 * turn o x y =
      turn o b y * along o b x - turn o b x * along o b y := by
    simp only [pencil_dist_sq,along,turn]
    ring
  simp only [angleKey,div_lt_div_iff₀ px py,div_le_div_iff₀ px py]
  constructor
  · constructor
    · intro h
      by_contra! neg
      have hn := mul_nonpos_of_nonneg_of_nonpos pa.le neg
      linarith only [jac,hn,h]
    · intro h
      have hp := mul_pos pa h
      linarith only [jac,hp]
  · constructor
    · intro h
      by_contra! neg
      have hn := mul_neg_of_pos_of_neg pa neg
      linarith only [jac,hn,h]
    · intro h
      have hp := mul_nonneg pa.le h
      linarith only [jac,hp]

private theorem frame_norm (o b x : Plane) :
    along o b x ^ 2 + turn o b x ^ 2 = dist o b ^ 2 * dist o x ^ 2 := by
  simp only [pencil_dist_sq,along,turn]
  ring

/-- At a fixed positive radius in the lens the angular key is injective. -/
theorem angleKey_inj {o b u u' : Plane} (hu : u ≠ o) (radius : dist o u = dist o u')
    (lu : dist b u ≤ dist o b) (lu' : dist b u' ≤ dist o b)
    (eq : angleKey o b u = angleKey o b u') : u = u' := by
  have rp : 0 < dist o u' := by rw [←radius]; exact dist_pos.mpr (Ne.symm hu)
  have hu' : u' ≠ o := Ne.symm (dist_pos.mp rp)
  have pu := along_pos hu lu
  have pu' := along_pos hu' lu'
  let t := angleKey o b u
  have a : turn o b u = t * along o b u := by
    exact (div_mul_cancel₀ _ pu.ne').symm
  have a' : turn o b u' = t * along o b u' := by
    change turn o b u' = angleKey o b u * along o b u'
    rw [eq]
    exact (div_mul_cancel₀ _ pu'.ne').symm
  have norm : along o b u ^ 2 + turn o b u ^ 2 = along o b u' ^ 2 + turn o b u' ^ 2 := by
    rw [frame_norm,frame_norm,radius]
  rw [a,a'] at norm
  have prod : (1+t^2)*(along o b u^2 - along o b u'^2)=0 := by
    linear_combination norm
  have same : along o b u=along o b u' := (sq_eq_sq₀ pu.le pu'.le).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (by positivity)))
  have vert : turn o b u=turn o b u' := by rw [a,a',same]
  have d : dist o b ^ 2 * dist u u' ^ 2 =
      (along o b u - along o b u')^2 + (turn o b u - turn o b u')^2 := by
    simp only [pencil_dist_sq,along,turn]
    ring
  rw [same,vert] at d
  have zero : dist o b ^ 2 * dist u u' ^ 2 = 0 := by simpa using d
  have du : dist u u' ^ 2 = 0 :=
    (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (axis_pos hu lu).ne')
  by_contra different
  exact (pow_pos (dist_pos.mpr different) 2).ne' du

/-- The sign of the chord comparison is the product of an oriented area
and the sum of two oriented areas. Only the compared radii must agree. -/
private theorem farther {o v u w : Plane} (radii : dist o u=dist o w)
    (orient : 0 < turn o u w*(turn o v u+turn o v w)) : dist v u<dist v w := by
  let X := (u 0-o 0)+(w 0-o 0)
  let Y := (u 1-o 1)+(w 1-o 1)
  have identity : (dist v w^2-dist v u^2)*(X^2+Y^2)=4*(turn o u w*(turn o v u+turn o v w)) := by
    have norm := congrArg (fun r : ℝ => r^2) radii
    simp only [pencil_dist_sq] at norm
    simp only [pencil_dist_sq,turn]
    dsimp [X,Y]
    linear_combination
      (2*((v 0-o 0)*((u 0-o 0)+(w 0-o 0))+
          (v 1-o 1)*((u 1-o 1)+(w 1-o 1)))-
        (((u 0-o 0)+(w 0-o 0))^2+((u 1-o 1)+(w 1-o 1))^2))*norm
  have pos : 0 < (dist v w^2-dist v u^2)*(X^2+Y^2) := by
    rw [identity]
    exact mul_pos (by norm_num) orient
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  by_contra! le
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
    (add_nonneg (sq_nonneg X) (sq_nonneg Y)))) pos

theorem further_right {o b v u u' : Plane} (hv : v ≠ o) (hu : u ≠ o)
    (radius : dist o u = dist o u') (lv : dist b v ≤ dist o b)
    (lu : dist b u ≤ dist o b) (lu' : dist b u' ≤ dist o b)
    (hvu : angleKey o b v ≤ angleKey o b u) (huu : angleKey o b u < angleKey o b u') :
    dist v u < dist v u' := by
  have rp : 0 < dist o u' := by rw [←radius]; exact dist_pos.mpr (Ne.symm hu)
  have hu' : u' ≠ o := Ne.symm (dist_pos.mp rp)
  exact farther radius (mul_pos ((key_order hu hu' lu lu').1.mp huu)
    (add_pos_of_nonneg_of_pos ((key_order hv hu lv lu).2.mp hvu)
      ((key_order hv hu' lv lu').1.mp (lt_of_le_of_lt hvu huu))))

theorem further_left {o b v u u' : Plane} (hv : v ≠ o) (hu : u ≠ o)
    (radius : dist o u = dist o u') (lv : dist b v ≤ dist o b)
    (lu : dist b u ≤ dist o b) (lu' : dist b u' ≤ dist o b)
    (huv : angleKey o b u ≤ angleKey o b v) (huu : angleKey o b u' < angleKey o b u) :
    dist v u < dist v u' := by
  have rp : 0 < dist o u' := by rw [←radius]; exact dist_pos.mpr (Ne.symm hu)
  have hu' : u' ≠ o := Ne.symm (dist_pos.mp rp)
  apply farther radius
  rw [turn_flip o u u',turn_flip o v u,turn_flip o v u']
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos ((key_order hu' hu lu' lu).1.mp huu))
    (add_neg_of_nonpos_of_neg (neg_nonpos.mpr ((key_order hu hv lu lv).2.mp huv))
      (neg_neg_of_pos ((key_order hu' hv lu' lv).1.mp (lt_of_lt_of_le huu huv))))

end PinnedPencils

namespace PinnedPencils

noncomputable section
open Finset
open scoped Classical

/-- The largest K values of a finite linearly ordered set. -/
def top {β : Type*} [LinearOrder β] (K : ℕ) (L : Finset β) : Finset β :=
  L.filter fun x => (L.filter (x < ·)).card < K

@[simp] theorem mem_top {β : Type*} [LinearOrder β] {K : ℕ} {L : Finset β} {x : β} :
    x ∈ top K L ↔ x ∈ L ∧ (L.filter (x < ·)).card < K := Finset.mem_filter

private theorem top_insert_min {β : Type*} [LinearOrder β] (K : ℕ) {s : Finset β}
    {a : β} (lower : ∀ b ∈ s, a < b) :
    top K (insert a s) = if s.card < K then insert a (top K s) else top K s := by
  classical
  have fresh : a ∉ s := fun h => (lt_irrefl a) (lower a h)
  have at_min : (insert a s).filter (a < ·) = s := by
    ext y
    rw [mem_filter, mem_insert]
    constructor
    · rintro ⟨eq | hy, hlt⟩
      · subst y
        exact (lt_irrefl _ hlt).elim
      · exact hy
    · intro hy
      exact ⟨Or.inr hy,lower y hy⟩
  have old_rank {y : β} (hy : y ∈ s) :
      (insert a s).filter (y < ·) = s.filter (y < ·) := by
    simp [Finset.filter_insert, not_lt_of_ge (lower y hy).le]
  ext y
  by_cases eq : y = a
  · subst y
    by_cases h : s.card < K <;> simp [h, at_min, fresh]
  · by_cases hy : y ∈ s
    · by_cases h : s.card < K <;> simp [eq, hy, h, old_rank hy]
    · by_cases h : s.card < K <;> simp [eq, hy, h]

theorem card_top {β : Type*} [LinearOrder β] (K : ℕ) (L : Finset β) :
    (top K L).card = min K L.card := by
  classical
  induction L using Finset.induction_on_min with
  | empty => simp [top]
  | insert a s lower ih =>
    have fresh : a ∉ s := fun h => (lt_irrefl a) (lower a h)
    have outside : a ∉ top K s := fun h => fresh (mem_top.mp h).1
    rw [top_insert_min K lower, Finset.card_insert_of_notMem fresh]
    by_cases h : s.card < K
    · rw [if_pos h, Finset.card_insert_of_notMem outside, ih]
      omega
    · rw [if_neg h, ih]
      omega

/-- Points with fewer than K larger keys in their row. -/
def high {α : Type*} (K : ℕ) (S : Finset α) (f : α → ℝ) : Finset α :=
  S.filter fun u => (S.filter fun v => f u < f v).card < K

/-- The extreme K positions at either end of the key order. -/
def ends {α : Type*} (K : ℕ) (S : Finset α) (f : α → ℝ) : Finset α :=
  high K S f ∪ high K S (fun x => -f x)

private theorem card_high_le {α : Type*} (K : ℕ) (S : Finset α) (f : α → ℝ)
    (inj : Set.InjOn f (↑S : Set α)) : (high K S f).card ≤ K := by
  classical
  have map : Set.MapsTo f (↑(high K S f) : Set α) (↑(top K (S.image f)) : Set ℝ) := by
    intro u hu
    obtain ⟨hu,small⟩ := Finset.mem_filter.mp hu
    refine mem_top.mpr ⟨mem_image_of_mem _ hu,?_⟩
    have same : (S.image f).filter (f u < ·) = (S.filter fun v => f u < f v).image f := by
      ext z
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hz⟩
        exact ⟨x,⟨hx,hz⟩,rfl⟩
      · rintro ⟨x,⟨hx,hz⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩,hz⟩
    rw [same]
    exact lt_of_le_of_lt Finset.card_image_le small
  have mono : Set.InjOn f (↑(high K S f) : Set α) :=
    fun _ ha _ hb eq => inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 eq
  calc
    (high K S f).card ≤ (top K (S.image f)).card := card_le_card_of_injOn f map mono
    _ = min K (S.image f).card := card_top _ _
    _ ≤ K := Nat.min_le_left _ _

theorem card_ends_le {α : Type*} (K : ℕ) (S : Finset α) (f : α → ℝ)
    (inj : Set.InjOn f (↑S : Set α)) : (ends K S f).card ≤ 2 * K := by
  classical
  have neginj : Set.InjOn (fun x => -f x) (↑S : Set α) :=
    fun _ ha _ hb eq => inj ha hb (neg_inj.mp eq)
  have plus := card_high_le K S f inj
  have minus := card_high_le K S _ neginj
  have hunion := Finset.card_union_le (high K S f) (high K S fun x => -f x)
  change (high K S f ∪ high K S (fun x => -f x)).card ≤ 2 * K
  omega

private theorem mem_high_of_top {α : Type*} {K : ℕ} {S : Finset α} {L : Finset ℝ}
    {f g : α → ℝ} {u : α} (hu : u ∈ S) (inj : Set.InjOn f (↑S : Set α))
    (outward : ∀ x ∈ S, ∀ y ∈ S, f u ≤ f x → f x < f y → g x < g y)
    (hglobal : ∀ x ∈ S, g u < g x → g x ∈ L) (large : g u ∈ top K L) :
    u ∈ high K S f := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨hu,lt_of_le_of_lt ?_ (mem_top.mp large).2⟩
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hx
    have h := outward u hu x hs le_rfl hx
    exact Finset.mem_filter.mpr ⟨hglobal x hs h,h⟩
  · intro x hx y hy eq
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨ht,hy⟩ := Finset.mem_filter.mp hy
    rcases lt_trichotomy (f x) (f y) with h|h|h
    · exact ((outward x hs y ht hx.le h).ne eq).elim
    · exact inj hs ht h
    · exact ((outward y ht x hs hy.le h).ne eq.symm).elim

/-- A distance in the global top K occurs at an extreme position of any row
on which distances strictly increase away from the centre key. -/
theorem mem_ends_of_top {α : Type*} {K : ℕ} {S : Finset α} {L : Finset ℝ}
    {f g : α → ℝ} {u : α} {c : ℝ} (hu : u ∈ S) (inj : Set.InjOn f (↑S : Set α))
    (left : ∀ x ∈ S, ∀ y ∈ S, f y ≤ c → f x < f y → g y < g x)
    (right : ∀ x ∈ S, ∀ y ∈ S, c ≤ f x → f x < f y → g x < g y)
    (hglobal : ∀ x ∈ S, g u < g x → g x ∈ L) (large : g u ∈ top K L) :
    u ∈ ends K S f := by
  classical
  rcases le_total c (f u) with h|h
  · apply Finset.mem_union_left
    exact mem_high_of_top hu inj (fun x hx y hy ux xy => right x hx y hy (h.trans ux) xy)
      hglobal large
  · apply Finset.mem_union_right
    have neginj : Set.InjOn (fun x => -f x) (↑S : Set α) :=
      fun _ ha _ hb eq => inj ha hb (neg_inj.mp eq)
    apply mem_high_of_top hu neginj _ hglobal large
    intro x hx y hy ux xy
    exact left y hy x hx ((neg_le_neg_iff.mp ux).trans h) (neg_lt_neg_iff.mp xy)

end
end PinnedPencils

open scoped Classical
open Filter
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
namespace PinnedPencils

private noncomputable def lengths (A : Finset Plane) : Finset ℝ :=
  A.offDiag.image (fun p => dist p.1 p.2)

private theorem length_mem {A : Finset Plane} {x y : Plane}
    (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) : dist x y ∈ lengths A :=
  Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩, rfl⟩

/-- The two distances to distinct centers determine a point up to reflection. -/
private theorem many_lengths (A : Finset Plane) {a b : Plane} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (k : ℕ) (hlarge : 2 * (k+1)^2 < A.card) : k ≤ (lengths A).card := by
  classical
  let f := fun x : Plane => (dist x a, dist x b)
  let L := insert 0 (lengths A)
  have memL {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) : dist x y ∈ L := by
    by_cases he : x = y
    · simp [L,he]
    · exact Finset.mem_insert_of_mem (length_mem hx hy he)
  have sub : A.image f ⊆ L ×ˢ L := by
    rintro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨memL hx ha,memL hx hb⟩
  have small (z : ℝ × ℝ) (_hz : z ∈ A.image f) : (A.filter (fun x => f x = z)).card ≤ 2 := by
    by_contra! hh
    obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp hh
    have data (x : Plane) (hx : x ∈ A.filter (fun x => f x = z)) :
        dist x a = z.1 ∧ dist x b = z.2 := by
      have h := (Finset.mem_filter.mp hx).2
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    obtain ⟨ua,ub⟩ := data u hu
    obtain ⟨va,vb⟩ := data v hv
    obtain ⟨wa,wb⟩ := data w hw
    have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V := Plane) finrank_euclideanSpace_fin hab huv ua va wa ub vb wb
    exact h.elim huw.symm hvw.symm
  have count := Finset.card_le_mul_card_image A 2 small
  have hi : (A.image f).card ≤ L.card * L.card := by
    simpa only [Finset.card_product] using Finset.card_le_card sub
  by_contra! h
  have hL : L.card ≤ k+1 := (Finset.card_insert_le _ _).trans (by omega)
  have hprod := Nat.mul_le_mul hL hL
  rw [sq] at hlarge
  omega

private noncomputable def shell (A : Finset Plane) (o : Plane) (r : ℝ) : Finset Plane :=
  (A.erase o).filter (fun x => dist o x = r)

private theorem shell_data {A : Finset Plane} {o x : Plane} {r : ℝ} (hx : x ∈ shell A o r) :
    x ∈ A ∧ x ≠ o ∧ dist o x = r := by
  obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hne,hA⟩ := Finset.mem_erase.mp hx
  exact ⟨hA,hne,hr⟩

private noncomputable def extremes (K : ℕ) (A : Finset Plane) (o b : Plane) (T : Finset ℝ) :
    Finset Plane := T.biUnion (fun r => ends K (shell A o r) (angleKey o b))

private theorem extremes_card (K : ℕ) {A : Finset Plane} {o b : Plane} (T : Finset ℝ)
    (lens : ∀ x ∈ A, dist b x ≤ dist o b) : (extremes K A o b T).card ≤ T.card * (2*K) := by
  classical
  have inj (r : ℝ) : Set.InjOn (angleKey o b) (shell A o r : Set Plane) := by
    intro x hx y hy hxy
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact angleKey_inj hxo (hxr.trans hyr.symm) (lens x hxA) (lens y hyA) hxy
  calc
    (extremes K A o b T).card ≤ ∑ r ∈ T, (ends K (shell A o r) (angleKey o b)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ T, 2*K := Finset.sum_le_sum (fun r _ => card_ends_le _ _ _ (inj r))
    _ = T.card * (2*K) := by simp

private theorem endpoint {K : ℕ} {A : Finset Plane} {o b v u : Plane} {T : Finset ℝ}
    (lens : ∀ x ∈ A, dist b x ≤ dist o b) (hu : u ∈ A) (hv : v ∈ A)
    (huc : u ≠ o) (hr : dist o u ∈ T)
    (outside : dist v u ∉ T) (rank : dist v u ∈ top K (lengths A)) :
    u ∈ extremes K A o b T := by
  classical
  have hvc : v ≠ o := by rintro rfl; exact outside hr
  let S := shell A o (dist o u)
  have hus : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huc,hu⟩,rfl⟩
  have right : ∀ x ∈ S, ∀ y ∈ S, angleKey o b v ≤ angleKey o b x →
      angleKey o b x < angleKey o b y → dist v x < dist v y := by
    intro x hx y hy hxv hxy
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact further_right hvc hxo (hxr.trans hyr.symm) (lens _ hv) (lens _ hxA) (lens _ hyA) hxv hxy
  have left : ∀ x ∈ S, ∀ y ∈ S, angleKey o b x ≤ angleKey o b v →
      angleKey o b y < angleKey o b x → dist v x < dist v y := by
    intro x hx y hy hxv hxy
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact further_left hvc hxo (hxr.trans hyr.symm) (lens _ hv) (lens _ hxA) (lens _ hyA) hxv hxy
  have realises (x : Plane) (hx : x ∈ S) (hgt : dist v u < dist v x) :
      dist v x ∈ lengths A :=
    length_mem hv (shell_data hx).1 (dist_pos.mp (lt_of_le_of_lt dist_nonneg hgt))
  have injective : Set.InjOn (angleKey o b) (S : Set Plane) := by
    intro x hx y hy eq
    obtain ⟨hxA,hxo,hxr⟩ := shell_data hx
    obtain ⟨hyA,_,hyr⟩ := shell_data hy
    exact angleKey_inj hxo (hxr.trans hyr.symm) (lens _ hxA) (lens _ hyA) eq
  apply Finset.mem_biUnion.mpr
  refine ⟨dist o u,hr,?_⟩
  exact mem_ends_of_top hus injective (fun x hx y hy hcy hxy => left y hy x hx hcy hxy)
    right realises rank

/-- Every non-pencil length among the K largest uses only uniformly many possible endpoints. -/
private theorem rare_of_top {K : ℕ} {A : Finset Plane} {a b : Plane} {T : Finset ℝ}
    (la : ∀ x ∈ A, dist b x ≤ dist a b) (lb : ∀ x ∈ A, dist a x ≤ dist b a)
    (cover : ∀ x ∈ A, dist a x ∈ T ∨ dist b x ∈ T)
    (large : (2 + 2 * (T.card * (2*K)))^2 ≤ A.card)
    {d : ℝ} (hd : d ∈ top K (lengths A)) (hdT : d ∉ T) : d ∈ rareDistances A := by
  classical
  let B := (({a,b} : Finset Plane) ∪ extremes K A a b T) ∪ extremes K A b a T
  have hs : B.card ≤ 2 + 2 * (T.card * (2*K)) := by
    have h1 := Finset.card_union_le (({a,b} : Finset Plane) ∪ extremes K A a b T) (extremes K A b a T)
    have h2 := Finset.card_union_le ({a,b} : Finset Plane) (extremes K A a b T)
    have h3 := Finset.card_le_two (a := a) (b := b)
    have h4 := extremes_card K T la
    have h5 := extremes_card K T lb
    change ((({a,b} : Finset Plane) ∪ extremes K A a b T) ∪ extremes K A b a T).card ≤ _
    omega
  have edge_end {x y : Plane} (hx : x ∈ A) (hy : y ∈ A) (hxy : dist y x = d) :
      x ∈ B := by
    by_cases hxa : x = a
    · simp [B,hxa]
    by_cases hxb : x = b
    · simp [B,hxb]
    rcases cover x hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (endpoint la hx hy hxa h
        (by rwa [hxy]) (by rwa [hxy])))
    · exact Finset.mem_union_right _ (endpoint lb hx hy hxb h (hxy ▸ hdT) (hxy ▸ hd))
  have sub : A.offDiag.filter (fun p => dist p.1 p.2 = d) ⊆ B ×ˢ B := by
    rintro ⟨x,y⟩ h
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp h
    obtain ⟨hx,hy,_⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_product.mpr ⟨edge_end hx hy ((dist_comm y x).trans he),edge_end hy hx he⟩
  have bound : (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card ≤ A.card := by
    calc
      _ ≤ (B ×ˢ B).card := Finset.card_le_card sub
      _ = B.card ^ 2 := by rw [Finset.card_product, sq]
      _ ≤ _ := (Nat.pow_le_pow_left hs 2).trans large
  have hdL := (mem_top.mp hd).1
  exact Finset.mem_filter.mpr ⟨hdL, OMA.R_erdos_132_R3_H2_R1.positive_mult hdL,
    (Nat.div_le_self _ 2).trans bound⟩

end PinnedPencils

open PinnedPencils in
theorem OMA.solution : OMA.R_erdos_132_R3_H2_R1.H3 := by
  classical
  intro M
  let K := 2*M
  let N := max (2*(K+1)^2+1) ((2 + 2*(M*(2*K)))^2)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  intro A a b D T hA ha hb hab bound mid hT cover
  have hN : N ≤ A.card := by simpa only [hA] using hn
  have hpos : 0 < D := by
    obtain ⟨p,_,q,_,_,hq⟩ := mid
    exact lt_of_le_of_lt dist_nonneg hq
  have hne : a ≠ b := dist_pos.mp (by simpa only [hab] using hpos)
  have hdist := many_lengths A ha hb hne K (lt_of_lt_of_le
    (Nat.lt_succ_self _) ((le_max_left _ _).trans hN))
  have hTop : (top K (lengths A)).card = K := by rw [card_top, Nat.min_eq_left hdist]
  let S := top K (lengths A) \ T
  have hs : M ≤ S.card := by
    have cut := Finset.le_card_sdiff T (top K (lengths A))
    change M ≤ (top K (lengths A) \ T).card
    rw [hTop] at cut
    dsimp [K] at cut
    omega
  apply hs.trans (Finset.card_le_card ?_)
  intro d hd
  obtain ⟨hdt,hout⟩ := Finset.mem_sdiff.mp hd
  apply rare_of_top (fun x hx => (bound b hb x hx).trans_eq hab.symm)
    (fun x hx => (bound a ha x hx).trans_eq ((dist_comm b a).trans hab).symm) cover _ hdt hout
  have mul := Nat.mul_le_mul_right (2*K) hT
  have hh : 2 + 2*(T.card*(2*K)) ≤ 2 + 2*(M*(2*K)) := by omega
  exact (Nat.pow_le_pow_left hh 2).trans ((le_max_right _ _).trans hN)
