import TwoPinnedRanks
import PlanarGram

namespace PinnedPencils.HighSpokes

open Finset OMA.S_erdos_132 Erdos132.PlanarGram
open PinnedPencils.CentralStars
open scoped Classical BigOperators

noncomputable section

private theorem folded (q u v w : ℝ) :
    gramPolynomial q u u v v w = 2*w*(4*q*u - q*w - (q+u-v)^2) := by
  unfold gramPolynomial
  ring

private theorem threshold_algebra {q u v w : ℝ} (qpos : 0 < q) (upos : q < 2*u)
    (vpos : q < 2*v) (u_le : u ≤ q) (v_le : v ≤ q) (w_le : w ≤ q)
    (relation : 4*q*u-q*w-(q+u-v)^2 = 0) : False := by
  have rest := mul_nonneg qpos.le (sub_nonneg.mpr w_le)
  rcases le_total u v with uv|vu
  · have middle := mul_nonneg (sub_nonneg.mpr uv) (show 0≤2*q-(v-u) by linarith)
    have strict := mul_pos (show 0 < 2*q by linarith) (sub_pos.mpr upos)
    nlinarith only [rest,middle,strict,relation]
  · have middle := mul_nonneg (sub_nonneg.mpr vu) (show 0≤2*q-(u-v) by linarith)
    have strict := mul_pos (show 0 < 2*q by linarith) (sub_pos.mpr vpos)
    nlinarith only [rest,middle,strict,relation]

/-- A pair of different symmetric two-circle intersections has a uniquely determined
squared separation. This version avoids division by the squared distance between pins. -/
theorem separation {a b x y : Site} (distinct : x≠y)
    (same_a : dist x a=dist y a) (same_b : dist x b=dist y b) :
    (dist a b)^2*(dist x y)^2 =
      4*(dist a b)^2*(dist x a)^2-((dist a b)^2+(dist x a)^2-(dist x b)^2)^2 := by
  have wpos : 0 < (dist x y)^2 := sq_pos_of_pos (dist_pos.mpr distinct)
  have shared := gram_eq_zero a b x y
  simp only [sqDist] at shared
  rw [dist_comm a x,dist_comm a y,dist_comm b x,dist_comm b y,←same_a,←same_b,folded] at shared
  have relation := (mul_eq_zero.mp shared).resolve_left (ne_of_gt (mul_pos (by norm_num) wpos))
  linarith only [relation]

/-- An arbitrary pair of squared radii can be used whenever its forced separation is
strictly larger than the diameter. -/
theorem unique_of_gap {A : Finset Site} {a b x y : Site}
    (diam : ∀ i∈A, ∀ j∈A, dist i j ≤ dist a b) (hx : x∈A) (hy : y∈A)
    (gap : ((dist a b)^2)^2 <
      4*(dist a b)^2*(dist x a)^2-((dist a b)^2+(dist x a)^2-(dist x b)^2)^2)
    (same_a : dist x a=dist y a) (same_b : dist x b=dist y b) : x=y := by
  by_contra different
  have exactGap := separation different same_a same_b
  have short : (dist x y)^2 ≤ (dist a b)^2 := by
    simpa only [pow_two] using mul_self_le_mul_self dist_nonneg (diam x hx y hy)
  have lim := mul_le_mul_of_nonneg_left short (sq_nonneg (dist a b))
  rw [exactGap] at lim
  nlinarith only [lim,gap]

/-- Inside a set of diameter D=dist a b, a pair of distances from a,b both above D/√2
uniquely specifies a site of the set. The two strict cutoffs use squared distances. -/
theorem unique {A : Finset Site} {a b x y : Site} (ha : a∈A) (hb : b∈A) (ne : a≠b)
    (diam : ∀ i∈A, ∀ j∈A, dist i j ≤ dist a b) (hx : x∈A) (hy : y∈A)
    (al : (dist a b)^2 < 2*(dist x a)^2) (bl : (dist a b)^2 < 2*(dist x b)^2)
    (same_a : dist x a=dist y a) (same_b : dist x b=dist y b) : x=y := by
  by_contra distinct
  have qpos : 0 < (dist a b)^2 := sq_pos_of_pos (dist_pos.mpr ne)
  have cap (i : Site) (hi : i∈A) (j : Site) (hj : j∈A) :
      (dist i j)^2 ≤ (dist a b)^2 := by
    simpa only [pow_two] using mul_self_le_mul_self dist_nonneg (diam i hi j hj)
  have eq := separation distinct same_a same_b
  exact threshold_algebra qpos al bl (cap x hx a ha) (cap x hx b hb) (cap x hx y hy)
    (by linarith only [eq])

/-- The overlap bound loses its factor of two when every selected spoke is above D/√2. -/
theorem double_spokes {A U : Finset Site} {a b : Site} (ha : a∈A) (hb : b∈A) (ne : a≠b)
    (sub : U⊆A) (diam : ∀ i∈A, ∀ j∈A, dist i j ≤ dist a b)
    (P : Finset ℝ) (high : ∀ d∈P, (dist a b)^2 < 2*d^2) :
    (spokes U a P ∩ spokes U b P).card ≤ P.card^2 := by
  classical
  let V := spokes U a P ∩ spokes U b P
  let maps := fun z : Site => (dist z a,dist z b)
  have inj : Set.InjOn maps (V : Set Site) := by
    intro x hx y hy equal
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    obtain ⟨ya,_⟩ := mem_inter.mp hy
    obtain ⟨hae,hbe⟩ := Prod.mk.inj equal
    exact unique ha hb ne diam (sub (mem_filter.mp xa).1) (sub (mem_filter.mp ya).1)
      (high _ (mem_filter.mp xa).2) (high _ (mem_filter.mp xb).2) hae hbe
  have enters : V.image maps ⊆ P ×ˢ P := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    exact mem_product.mpr ⟨(mem_filter.mp xa).2,(mem_filter.mp xb).2⟩
  calc
    V.card = (V.image maps).card := (card_image_of_injOn inj).symm
    _ ≤ (P ×ˢ P).card := card_le_card enters
    _ = P.card^2 := by simp [sq]

/-- Each ordered pair in the high subpalette costs one fewer possible common site,
including when other palette entries lie below the threshold. -/
theorem palette_overlap {A U : Finset Site} {a b : Site} (ha : a∈A) (hb : b∈A) (ne : a≠b)
    (sub : U⊆A) (diam : ∀ i∈A, ∀ j∈A, dist i j ≤ dist a b)
    (P Q : Finset ℝ) (chosen : Q⊆P) (high : ∀ d∈Q, (dist a b)^2 < 2*d^2) :
    (spokes U a P ∩ spokes U b P).card + Q.card^2 ≤ 2*P.card^2 := by
  classical
  let V := spokes U a P ∩ spokes U b P
  let f := fun x : Site => (dist x a,dist x b)
  let all := P ×ˢ P
  let good := Q ×ˢ Q
  have enters (x : Site) (hx : x∈V) : f x∈all := by
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    exact mem_product.mpr ⟨(mem_filter.mp xa).2,(mem_filter.mp xb).2⟩
  have into (x : Site) (hx : x∈V) : x∈A := sub (mem_filter.mp (mem_inter.mp hx).1).1
  have cap (z : ℝ × ℝ) (_ : z∈all) :
      (V.filter fun x => f x=z).card + (if z∈good then 1 else 0) ≤ 2 := by
    obtain ⟨r,s⟩ := z
    by_cases hit : (r,s)∈good
    · rw [if_pos hit]
      have limit : (V.filter fun x => f x=(r,s)).card ≤ 1 := by
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨xmem,xv⟩ := mem_filter.mp hx
        obtain ⟨ymem,yv⟩ := mem_filter.mp hy
        obtain ⟨xr,xs⟩ := Prod.mk.inj xv
        obtain ⟨yr,ys⟩ := Prod.mk.inj yv
        obtain ⟨hr,hs⟩ := mem_product.mp hit
        exact unique ha hb ne diam (into x xmem) (into y ymem)
          (by rw [xr]; exact high r hr) (by rw [xs]; exact high s hs)
          (xr.trans yr.symm) (xs.trans ys.symm)
      omega
    · rw [if_neg hit,Nat.add_zero]
      have incl : (V.filter fun x => f x=(r,s)) ⊆ V.filter (fun x => dist x a=r ∧ dist x b=s) := by
        intro x hx
        obtain ⟨hm,hf⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hm,Prod.mk.inj hf⟩
      exact (card_le_card incl).trans (OMA.R_erdos_132_R2.card_circle_inter_le_two V a b ne r s)
  have groups := card_eq_sum_card_fiberwise (s:=V) (t:=all) (f:=f) enters
  have filter_eq : all.filter (fun z => z∈good) = good := by
    ext z
    constructor
    · exact fun hz => (mem_filter.mp hz).2
    · intro hz
      obtain ⟨hq,hs⟩ := mem_product.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨chosen hq,chosen hs⟩,hz⟩
  have indicators : (∑ z∈all, if z∈good then (1:ℕ) else 0) = good.card := by
    rw [←sum_filter]
    simp [filter_eq]
  have summed := sum_le_sum cap
  rw [sum_add_distrib,←groups,indicators] at summed
  simpa [all,good,sq,Nat.mul_comm] using summed

/-- The mixed-palette saving transfers without loss to deletion of the two pins. -/
theorem incident_penalty {A : Finset Site} {a b : Site} (ha : a∈A) (hb : b∈A) (ne : a≠b)
    (diam : ∀ i∈A, ∀ j∈A, dist i j ≤ dist a b)
    (P Q : Finset ℝ) (chosen : Q⊆P) (high : ∀ d∈Q, (dist a b)^2 < 2*d^2)
    (absent : dist b a∉P) :
    incidentCount (rest A a b) a b P + 2 + Q.card^2 ≤ A.card+2*P.card^2 := by
  classical
  let U := rest A a b
  have sub : U⊆A := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have overlap := palette_overlap ha hb ne sub diam P Q chosen high
  have union : spokes U a P ∪ spokes U b P ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> exact (mem_filter.mp h).1
  have joined := card_le_card union
  have balance := card_union_add_card_inter (spokes U a P) (spokes U b P)
  have first := card_erase_add_one ha
  have second := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hb⟩ : b∈A.erase a)
  have usize : U.card+2=A.card := by change ((A.erase a).erase b).card+2=A.card;omega
  change incidentCount U a b P + 2 + Q.card^2 ≤ A.card+2*P.card^2
  simp only [incidentCount,if_neg absent,Nat.add_zero]
  omega

/-- For h chosen high values among the two frequent radii, at least n−4+h²
selected noncentral edges remain, including the mixed h=1 case. -/
theorem frequent_penalty {A : Finset Site} {a b : Site} (ha : a∈A) (hb : b∈A) (ne : a≠b)
    (diam : ∀ i∈A, ∀ j∈A, dist i j ≤ dist a b) {e f : ℝ} (diff : e≠f)
    (efreq : A.card<pairMultiplicity A e) (ffreq : A.card<pairMultiplicity A f)
    (Q : Finset ℝ) (chosen : Q⊆({e,f}:Finset ℝ)) (high : ∀ d∈Q, (dist a b)^2 < 2*d^2) :
    A.card + Q.card^2 ≤ pairMultiplicity (rest A a b) e + pairMultiplicity (rest A a b) f + 4 := by
  classical
  have cap := diameter_count_le ne diam
  have missing : dist b a ∉ ({e,f}:Finset ℝ) := by
    rw [dist_comm b a]
    intro h
    rcases mem_insert.mp h with equal|last
    · rw [←equal] at efreq
      exact (not_lt_of_ge cap) efreq
    · have equal := mem_singleton.mp last
      rw [←equal] at ffreq
      exact (not_lt_of_ge cap) ffreq
  have budget := incident_penalty ha hb ne diam {e,f} Q chosen high missing
  have total := erase_pins_exact A ha hb ne ({e,f}:Finset ℝ)
  have fresh : e∉({f}:Finset ℝ) := by simpa using diff
  have size : ({e,f}:Finset ℝ).card=2 := by simp [diff]
  rw [size] at budget
  simp only [sum_insert fresh,sum_singleton] at total
  omega

/-- The exact high-radius improvement at two frequent lengths. There are at least n
selected edges left after removing both diameter sites. -/
theorem frequent_inside {A : Finset Site} {a b : Site} (ha : a∈A) (hb : b∈A)
    (ne : a≠b) (diam : ∀ x∈A, ∀ y∈A, dist x y ≤ dist a b)
    {e f : ℝ} (diff : e≠f) (efreq : A.card<pairMultiplicity A e)
    (ffreq : A.card<pairMultiplicity A f) (ehigh : (dist a b)^2<2*e^2)
    (fhigh : (dist a b)^2<2*f^2) :
    A.card ≤ pairMultiplicity (rest A a b) e+pairMultiplicity (rest A a b) f := by
  classical
  let P : Finset ℝ := {e,f}
  have high (d : ℝ) (hd : d∈P) : (dist a b)^2<2*d^2 := by
    rcases mem_insert.mp hd with rfl|h
    · exact ehigh
    · simpa only [mem_singleton.mp h] using fhigh
  have size : P.card=2 := by simp [P,diff]
  have bound := frequent_penalty ha hb ne diam diff efreq ffreq P (fun _ h => h) high
  rw [size] at bound
  omega

/-- Above the squared half-diameter threshold the support bound loses no additive
constant, even after both diameter pins are deleted. -/
theorem geometry {A B : Finset Site} {a b : Site} (ha : a∈A) (hb : b∈A)
    (ne : a≠b) (diam : ∀ x∈A, ∀ y∈A, dist x y ≤ dist a b) (sub : B⊆A)
    {e f : ℝ} (epos : 0<e) (lt : e<f) (hf : f∈TwoPinnedRanks.lengths A)
    (efreq : A.card < pairMultiplicity A e) (ffreq : A.card < pairMultiplicity A f)
    (ehigh : (dist a b)^2<2*e^2) (fhigh : (dist a b)^2<2*f^2)
    {R : ℕ} (he : (TwoPinnedRanks.above A e).card < R+2)
    (supports : ∀ x∈rest A a b, ∀ y∈rest A a b, x≠y →
      (dist x y=e ∨ dist x y=f) → x∈B) :
    A.card ≤ (8*R+6)*B.card :=
  (frequent_inside ha hb ne diam lt.ne efreq ffreq ehigh fhigh).trans
    (TwoPinnedRanks.restricted_rank_sum sub epos lt hf he supports)

end
end PinnedPencils.HighSpokes

#print axioms PinnedPencils.HighSpokes.separation
#print axioms PinnedPencils.HighSpokes.unique_of_gap
#print axioms PinnedPencils.HighSpokes.unique
#print axioms PinnedPencils.HighSpokes.double_spokes
#print axioms PinnedPencils.HighSpokes.palette_overlap
#print axioms PinnedPencils.HighSpokes.incident_penalty
#print axioms PinnedPencils.HighSpokes.frequent_penalty
#print axioms PinnedPencils.HighSpokes.frequent_inside
#print axioms PinnedPencils.HighSpokes.geometry
