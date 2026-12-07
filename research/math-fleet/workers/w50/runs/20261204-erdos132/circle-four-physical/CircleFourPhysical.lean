import CircleFourCycle
import CircleFourPack

namespace Erdos132.CircleFourMeasurements
open Finset
open scoped Classical

/-- All ranges from the observations in P to the sites in B, including
zero when an observer lies among those sites. -/
noncomputable def palette (P B : Finset ℂ) : Finset ℝ :=
  (P ×ˢ B).image (fun e => dist e.2 e.1)

private theorem member (P B : Finset ℂ) {p b : ℂ} (hp : p∈P) (hb : b∈B) :
    dist b p∈palette P B :=
  mem_image.mpr ⟨(p,b),mem_product.mpr ⟨hp,hb⟩,rfl⟩

private noncomputable def rank (L : Finset ℝ) (pos : 0<L.card) (d : ℝ) : Fin L.card :=
  if hd : d∈L then (L.orderIsoOfFin rfl).symm ⟨d,hd⟩ else ⟨0,pos⟩

private theorem label_rank (L : Finset ℝ) (pos : 0<L.card) (d : ℝ) (hd : d∈L) :
    L.orderEmbOfFin rfl (rank L pos d)=d := by
  change ((L.orderIsoOfFin rfl (rank L pos d) : {x // x∈L}) : ℝ)=d
  simp only [rank,dif_pos hd,OrderIso.apply_symm_apply]

private theorem row_size (B P : Finset ℂ) (r : ℝ) (p : ℂ) (hp : p∈P) (away : p≠0)
    (circle : ∀b∈B,‖b‖=r) : B.card≤2*(palette P B).card := by
  classical
  apply card_le_mul_card_image_of_maps_to (fun b hb => member P B hp hb) 2
  intro d _
  apply two_ranges _ 0 p away.symm r d
  intro b hb
  exact ⟨(dist_zero_right b).trans (circle b (mem_filter.mp hb).1),(mem_filter.mp hb).2⟩

private theorem accumulated (B Q : Finset ℂ) (f : Sample→ℕ) (k : ℕ)
    (rows : ∀p∈B,∀q∈Q,(∑b∈B,f (p,q,b))≤2*k) :
    (∑e∈B ×ˢ (Q ×ˢ B),f e)*B.card≤2*k*(B ×ˢ (Q ×ˢ B)).card := by
  classical
  have total : (∑e∈B ×ˢ (Q ×ˢ B),f e)≤B.card*(Q.card*(2*k)) := calc
    _=∑p∈B,∑q∈Q,∑b∈B,f (p,q,b) := by simp only [sum_product]
    _≤∑_p∈B,∑_q∈Q,2*k := sum_le_sum (fun p hp => sum_le_sum (fun q hq => rows p hp q hq))
    _=_ := by simp
  calc
    _≤(B.card*(Q.card*(2*k)))*B.card := Nat.mul_le_mul_right _ total
    _=_ := by simp only [card_product];ring

/-- Four Euclidean distance measurements suffice to encode a core pin,
observer of specified positive radius, and a cyclic starting site up
to eight normalized positions. All m²·s placements are counted. -/
theorem mixed_spectrum (B Q : Finset ℂ) (r : ℝ) (positive : 0<r) (many : 2≤B.card)
    (circle : ∀b∈B,‖b‖=r) (noncentral : ∀q∈Q,q≠0)
    (radii : ∀q∈Q,∀q'∈Q,‖q‖=‖q'‖ → q=q') :
    B.card^4*Q.card≤5184*(palette B B).card^2*(palette Q B).card^2 := by
  classical
  by_cases hasQ : Q.Nonempty
  · obtain ⟨q₀,hq₀⟩ := hasQ
    obtain ⟨p₀,hp₀⟩ := card_pos.mp (show 0<B.card by omega)
    have away (p : ℂ) (hp : p∈B) : p≠0 := by
      intro zero
      have eq := circle p hp
      rw [zero,norm_zero] at eq
      linarith
    let U := palette B B
    let V := palette Q B
    have us : B.card≤2*U.card := row_size B B r p₀ hp₀ (away _ hp₀) circle
    have vs : B.card≤2*V.card := row_size B Q r q₀ hq₀ (noncentral _ hq₀) circle
    have up : 0<U.card := by omega
    have vp : 0<V.card := by omega
    let C := full_cycle B r circle many
    let next (b : ℂ) := circleMap 0 r (C.h b)
    let E : Finset Sample := B ×ˢ (Q ×ˢ B)
    let u (e : Sample) := rank U up (dist e.2.2 e.1)
    let u' (e : Sample) := rank U up (dist (next e.2.2) e.1)
    let v (e : Sample) := rank V vp (dist e.2.2 e.2.1)
    let v' (e : Sample) := rank V vp (dist (next e.2.2) e.2.1)
    have sites (e : Sample) (he : e∈E) : e.1∈B ∧ e.2.1∈Q ∧ e.2.2∈B :=
      ⟨(mem_product.mp he).1,mem_product.mp (mem_product.mp he).2⟩
    have scores (P : Finset ℂ) (p : ℂ) (hp : p∈P) (nz : p≠0) (pos : 0<(palette P B).card) :
        (∑b∈B,jump (rank (palette P B) pos (dist b p)).val
          (rank (palette P B) pos (dist (next b) p)).val)≤2*(palette P B).card := by
      apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.sub_le (palette P B).card 1))
      apply circle_rank_variation B C.l C.h C.a r positive C.limits C.separated p nz
        ((palette P B).orderEmbOfFin rfl)
      intro b hb
      rw [C.start b hb]
      exact ⟨(label_rank _ pos _ (member P B hp hb)).symm,
        (label_rank _ pos _ (member P B hp (C.follows b hb).1)).symm⟩
    apply pack_ranks E B.card Q.card U.card V.card (by omega) us vs
      (by simp only [E,card_product];ring) u u' v v'
    · exact accumulated B Q _ U.card (fun p hp _ _ => scores B p hp (away p hp) up)
    · exact accumulated B Q _ V.card (fun _ _ q hq => scores Q q hq (noncentral q hq) vp)
    · intro T sub i i' j j' fixed
      apply normalized_fibre T next r positive (U.orderEmbOfFin rfl i) (U.orderEmbOfFin rfl i')
        (V.orderEmbOfFin rfl j) (V.orderEmbOfFin rfl j')
      · intro e he
        obtain ⟨p,q,b⟩ := sites e (sub he)
        exact ⟨circle _ p,circle _ b,circle _ (C.follows _ b).1,
          (C.follows _ b).2,noncentral _ q⟩
      · intro e he t ht eq
        exact radii _ (sites e (sub he)).2.1 _ (sites t (sub ht)).2.1 eq
      · intro e he
        obtain ⟨p,q,b⟩ := sites e (sub he)
        obtain ⟨iu,iu',jv,jv'⟩ := fixed e he
        rw [←iu,←iu',←jv,←jv']
        have nb := (C.follows _ b).1
        refine ⟨?_,(label_rank U up _ (member B B p nb)).symm,?_,?_⟩
        · exact (dist_comm _ _).trans (label_rank U up _ (member B B p b)).symm
        · exact (dist_comm _ _).trans (label_rank V vp _ (member Q B q b)).symm
        · exact (dist_comm _ _).trans (label_rank V vp _ (member Q B q nb)).symm
  · rw [not_nonempty_iff_eq_empty.mp hasQ]
    simp

end Erdos132.CircleFourMeasurements
#print axioms Erdos132.CircleFourMeasurements.mixed_spectrum
