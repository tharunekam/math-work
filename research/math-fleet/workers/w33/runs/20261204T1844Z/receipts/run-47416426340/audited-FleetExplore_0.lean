import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Exact criterion for replacing one vertex star in a C4-free graph

The only possible new four-cycles after replacing the edges at `v` consist
of two selected neighbors and a common neighbor away from `v`. The theorem
below is stated for arbitrary simple graphs. It can support a finite local
optimality certificate without asserting global extremality.
-/

open SimpleGraph

namespace MathFleet.W33.StarReplacement

variable {V : Type*} [DecidableEq V]

def replaceStar (G : SimpleGraph V) (v : V) (S : Set V) (hv : v ∉ S) :
    SimpleGraph V where
  Adj x y := if x = v then y ∈ S else if y = v then x ∈ S else G.Adj x y
  symm.symm x y h := by
    by_cases hx : x = v
    · by_cases hy : y = v <;> simpa [hx, hy] using h
    · by_cases hy : y = v
      · simpa [hx, hy] using h
      · have hxy : G.Adj x y := by simpa [hx, hy] using h
        simpa [hx, hy] using hxy.symm
  loopless.irrefl x := by
    by_cases hx : x = v
    · simpa [hx] using hv
    · simpa [hx] using (G.irrefl : ¬ G.Adj x x)

@[simp]
lemma replaceStar_adj_center (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) (x : V) : (replaceStar G v S hv).Adj v x ↔ x ∈ S := by
  simp [replaceStar]

@[simp]
lemma replaceStar_adj_of_ne (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    (replaceStar G v S hv).Adj x y ↔ G.Adj x y := by
  simp [replaceStar, hx, hy]

lemma replaceStar_le_of (G K : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) (hGK : G ≤ K) (hS : ∀ x ∈ S, K.Adj v x) :
    replaceStar G v S hv ≤ K := by
  intro x y h
  by_cases hx : x = v
  · subst x
    exact hS y ((replaceStar_adj_center G v S hv y).mp h)
  by_cases hy : y = v
  · subst y
    exact (hS x ((replaceStar_adj_center G v S hv x).mp h.symm)).symm
  exact hGK ((replaceStar_adj_of_ne G v S hv hx hy).mp h)

theorem replaceStar_c4_free_iff (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) (hG : ¬ cycleGraph 4 ⊑ G) :
    (¬ cycleGraph 4 ⊑ replaceStar G v S hv) ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∀ z, z ≠ v → ¬ (G.Adj x z ∧ G.Adj y z) := by
  let R := replaceStar G v S hv
  have hne (x : V) (hx : x ∈ S) : x ≠ v := by
    intro heq
    subst x
    exact hv hx
  have hcenter (x : V) : R.Adj v x ↔ x ∈ S :=
    replaceStar_adj_center G v S hv x
  have haway {x y : V} (hx : x ≠ v) (hy : y ≠ v) : R.Adj x y ↔ G.Adj x y :=
    replaceStar_adj_of_ne G v S hv hx hy
  constructor
  · intro hfree x hx y hy hxy z hz
    rintro ⟨hxz, hyz⟩
    exact hfree (OMA.R_Erdos86_erdos_86_R2.four_cycle R
      ((hcenter x).mpr hx)
      ((haway (hne x hx) hz).mpr hxz)
      ((haway hz (hne y hy)).mpr hyz.symm)
      ((hcenter y).mpr hy).symm (Ne.symm hz) hxy)
  · intro hcriterion
    have hcenter_forbidden {a b c d : V}
        (ab : R.Adj a b) (bc : R.Adj b c) (cd : R.Adj c d) (da : R.Adj d a)
        (hac : a ≠ c) (hbd : b ≠ d) (ha : a = v) : False := by
      subst a
      have hb : b ∈ S := (hcenter b).mp ab
      have hd : d ∈ S := (hcenter d).mp da.symm
      exact hcriterion b hb d hd hbd c (Ne.symm hac)
        ⟨(haway (hne b hb) (Ne.symm hac)).mp bc,
          (haway (hne d hd) (Ne.symm hac)).mp cd.symm⟩
    rintro ⟨f⟩
    have e01 : R.Adj (f 0) (f 1) :=
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj (0 : Fin 4) 1)
    have e12 : R.Adj (f 1) (f 2) :=
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj (1 : Fin 4) 2)
    have e23 : R.Adj (f 2) (f 3) :=
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj (2 : Fin 4) 3)
    have e30 : R.Adj (f 3) (f 0) :=
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj (3 : Fin 4) 0)
    have h02 : f (0 : Fin 4) ≠ f 2 := by
      intro h
      exact (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
    have h13 : f (1 : Fin 4) ≠ f 3 := by
      intro h
      exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h)
    by_cases h0 : f 0 = v
    · exact hcenter_forbidden e01 e12 e23 e30 h02 h13 h0
    by_cases h1 : f 1 = v
    · exact hcenter_forbidden e12 e23 e30 e01 h13 (Ne.symm h02) h1
    by_cases h2 : f 2 = v
    · exact hcenter_forbidden e23 e30 e01 e12 (Ne.symm h02) (Ne.symm h13) h2
    by_cases h3 : f 3 = v
    · exact hcenter_forbidden e30 e01 e12 e23 (Ne.symm h13) h02 h3
    exact hG (OMA.R_Erdos86_erdos_86_R2.four_cycle G
      ((haway h0 h1).mp e01) ((haway h1 h2).mp e12)
      ((haway h2 h3).mp e23) ((haway h3 h0).mp e30) h02 h13)

section Finite

open scoped Classical

variable [Fintype V]

lemma replaceStar_outsideEdges (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) :
    ((replaceStar G v S hv).edgeFinset.filter fun e => v ∉ e) =
      (G.edgeFinset.filter fun e => v ∉ e) := by
  ext e
  refine Sym2.inductionOn e ?_
  intro x y
  by_cases hx : x = v
  · subst x
    simp
  by_cases hy : y = v
  · subst y
    simp
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rw [replaceStar_adj_of_ne G v S hv hx hy]

lemma replaceStar_edgeCard_le_iff (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∉ S) :
    (replaceStar G v S hv).edgeFinset.card ≤ G.edgeFinset.card ↔
      (replaceStar G v S hv).degree v ≤ G.degree v := by
  have hdecomp (H : SimpleGraph V) :
      H.degree v + (H.edgeFinset.filter fun e => v ∉ e).card = H.edgeFinset.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := H.edgeFinset) (fun e => v ∈ e)
    rw [← H.incidenceFinset_eq_filter v, H.card_incidenceFinset_eq_degree v] at h
    exact h
  have hR := hdecomp (replaceStar G v S hv)
  have hG := hdecomp G
  rw [replaceStar_outsideEdges G v S hv] at hR
  omega

lemma replaceStar_degree_center (G : SimpleGraph V) (v : V) (S : Finset V)
    (hv : v ∉ S) : (replaceStar G v (S : Set V) hv).degree v = S.card := by
  have hN : (replaceStar G v (S : Set V) hv).neighborFinset v = S := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    exact replaceStar_adj_center G v (S : Set V) hv x
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN]

theorem replaceStar_edgeCard_le_iff_card (G : SimpleGraph V) (v : V) (S : Finset V)
    (hv : v ∉ S) :
    (replaceStar G v (S : Set V) hv).edgeFinset.card ≤ G.edgeFinset.card ↔
      S.card ≤ G.degree v := by
  rw [replaceStar_edgeCard_le_iff, replaceStar_degree_center]

end Finite

end MathFleet.W33.StarReplacement


/-
Exact degree-energy change under a star replacement. The energy is the
integer sum of squared degrees. The identity is unconditional; legal-star
constraints are supplied independently by `replaceStar_c4_free_iff`.
-/

namespace MathFleet.W33.StarEnergy

open MathFleet.W33.StarReplacement
open Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def degreeEnergy (G : SimpleGraph V) : ℤ :=
  ∑ x : V, (G.degree x : ℤ) ^ 2

lemma degree_change_off_center (G : SimpleGraph V) (v : V) (S : Finset V)
    (hv : v ∉ S) {x : V} (hx : x ≠ v) :
    ((replaceStar G v (S : Set V) hv).degree x : ℤ) =
      (G.degree x : ℤ) + (if x ∈ S then 1 else 0) -
        (if G.Adj v x then 1 else 0) := by
  let R := replaceStar G v (S : Set V) hv
  have herase : (R.neighborFinset x).erase v = (G.neighborFinset x).erase v := by
    ext z
    by_cases hz : z = v
    · subst z
      simp
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    rw [replaceStar_adj_of_ne G v (S : Set V) hv hx hz]
  have hsplit (F : Finset V) :
      (F.card : ℤ) = ((F.erase v).card : ℤ) + (if v ∈ F then 1 else 0) := by
    by_cases hmem : v ∈ F
    · simp only [if_pos hmem]
      exact_mod_cast (Finset.card_erase_add_one hmem).symm
    · simp [hmem]
  have hmemR : v ∈ R.neighborFinset x ↔ x ∈ S :=
    (SimpleGraph.mem_neighborFinset R x v).trans
      ((R.adj_comm x v).trans (replaceStar_adj_center G v (S : Set V) hv x))
  have hmemG : v ∈ G.neighborFinset x ↔ G.Adj v x :=
    (SimpleGraph.mem_neighborFinset G x v).trans (G.adj_comm x v)
  have hR := hsplit (R.neighborFinset x)
  have hG := hsplit (G.neighborFinset x)
  rw [SimpleGraph.card_neighborFinset_eq_degree, herase] at hR
  simp only [hmemR] at hR
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hG
  simp only [hmemG] at hG
  change (R.degree x : ℤ) = (G.degree x : ℤ) +
    (if x ∈ S then 1 else 0) - (if G.Adj v x then 1 else 0)
  rw [hR, hG]
  ring

lemma degree_square_change (G : SimpleGraph V) (v : V) (S : Finset V)
    (hv : v ∉ S) (x : V) :
    ((replaceStar G v (S : Set V) hv).degree x : ℤ) ^ 2 - (G.degree x : ℤ) ^ 2 =
      (if x = v then (S.card : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2 else 0) +
      (if x ∈ S \ G.neighborFinset v then 2 * (G.degree x : ℤ) + 1 else 0) +
      (if x ∈ G.neighborFinset v \ S then 1 - 2 * (G.degree x : ℤ) else 0) := by
  by_cases hx : x = v
  · subst x
    rw [replaceStar_degree_center G v S hv]
    simp [hv, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
  · rw [degree_change_off_center G v S hv hx]
    by_cases hS : x ∈ S <;> by_cases hG : G.Adj v x <;>
      simp [hx, hS, hG, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] <;> ring

lemma sum_indicator (T : Finset V) (f : V → ℤ) :
    (∑ x : V, if x ∈ T then f x else 0) = ∑ x ∈ T, f x := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

theorem degreeEnergy_replaceStar (G : SimpleGraph V) (v : V) (S : Finset V)
    (hv : v ∉ S) :
    degreeEnergy (replaceStar G v (S : Set V) hv) - degreeEnergy G =
      (S.card : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2 +
      2 * ((∑ x ∈ S \ G.neighborFinset v, (G.degree x : ℤ)) -
        (∑ x ∈ G.neighborFinset v \ S, (G.degree x : ℤ))) +
      ((S \ G.neighborFinset v).card : ℤ) +
      ((G.neighborFinset v \ S).card : ℤ) := by
  let A := S \ G.neighborFinset v
  let B := G.neighborFinset v \ S
  let D : ℤ := (S.card : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2
  calc
    degreeEnergy (replaceStar G v (S : Set V) hv) - degreeEnergy G =
        ∑ x : V, ((if x = v then D else 0) +
          (if x ∈ A then 2 * (G.degree x : ℤ) + 1 else 0) +
          (if x ∈ B then 1 - 2 * (G.degree x : ℤ) else 0)) := by
      unfold degreeEnergy
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      exact degree_square_change G v S hv x
    _ = D + (∑ x ∈ A, (2 * (G.degree x : ℤ) + 1)) +
        (∑ x ∈ B, (1 - 2 * (G.degree x : ℤ))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_indicator A, sum_indicator B]
      simp
    _ = (S.card : ℤ) ^ 2 - (G.degree v : ℤ) ^ 2 +
        2 * ((∑ x ∈ S \ G.neighborFinset v, (G.degree x : ℤ)) -
          (∑ x ∈ G.neighborFinset v \ S, (G.degree x : ℤ))) +
        ((S \ G.neighborFinset v).card : ℤ) +
        ((G.neighborFinset v \ S).card : ℤ) := by
      dsimp only [A, B, D]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring

theorem degreeEnergy_equal_size_replaceStar (G : SimpleGraph V) (v : V) (S : Finset V)
    (hv : v ∉ S) (hsize : S.card = G.degree v) :
    degreeEnergy (replaceStar G v (S : Set V) hv) - degreeEnergy G =
      2 * ((∑ x ∈ S \ G.neighborFinset v, (G.degree x : ℤ)) -
        (∑ x ∈ G.neighborFinset v \ S, (G.degree x : ℤ)) +
        ((S \ G.neighborFinset v).card : ℤ)) := by
  have hcards : S.card = (G.neighborFinset v).card := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hsize
  have hdiff : (S \ G.neighborFinset v).card = (G.neighborFinset v \ S).card :=
    Finset.card_sdiff_comm hcards
  rw [degreeEnergy_replaceStar G v S hv, hsize, ← hdiff]
  ring

theorem minimum_energy_exchange_inequality (G : SimpleGraph V) (v : V) (S : Finset V)
    (hv : v ∉ S) (hsize : S.card = G.degree v)
    (hmin : degreeEnergy G ≤ degreeEnergy (replaceStar G v (S : Set V) hv)) :
    (∑ x ∈ G.neighborFinset v \ S, (G.degree x : ℤ)) ≤
      (∑ x ∈ S \ G.neighborFinset v, (G.degree x : ℤ)) +
        ((S \ G.neighborFinset v).card : ℤ) := by
  have hchange := degreeEnergy_equal_size_replaceStar G v S hv hsize
  linarith

end MathFleet.W33.StarEnergy
#print "FLEET_AUDIT_274a25e462ac5e4f9b68259908415fd8"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_adj_center
#print "FLEET_AUDIT_b48f6ef8a35a598087f82a9928d20e46"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_adj_of_ne
#print "FLEET_AUDIT_6a59ae9aefbdcad61d8aa6fb710dbd8d"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_le_of
#print "FLEET_AUDIT_3e6a794dfa23dfdec2a8878259839167"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_c4_free_iff
#print "FLEET_AUDIT_7a045f6ba59113005ff0549db273575e"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_outsideEdges
#print "FLEET_AUDIT_f366d9ac447a7262f41b688c230289c9"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_edgeCard_le_iff
#print "FLEET_AUDIT_ee723ff8715f479fa979e2369340369d"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_degree_center
#print "FLEET_AUDIT_3bd5493d06d9f7e0b7a272a55b8e158f"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_edgeCard_le_iff_card
#print "FLEET_AUDIT_35cdd194a1844a3ad1c1b04e0e5b9121"
#print axioms _root_.MathFleet.W33.StarEnergy.degree_change_off_center
#print "FLEET_AUDIT_66c0f09a3f34f2aa9f2ed9421d338824"
#print axioms _root_.MathFleet.W33.StarEnergy.degree_square_change
#print "FLEET_AUDIT_17deb40eb4500e272b66ca537549d689"
#print axioms _root_.MathFleet.W33.StarEnergy.sum_indicator
#print "FLEET_AUDIT_59fbfacf95863290ea344d55d80ab50a"
#print axioms _root_.MathFleet.W33.StarEnergy.degreeEnergy_replaceStar
#print "FLEET_AUDIT_32c47ebd7ab1493b773d9dbfd4841466"
#print axioms _root_.MathFleet.W33.StarEnergy.degreeEnergy_equal_size_replaceStar
#print "FLEET_AUDIT_b76b84862e00b3dc819096a0b8505b7e"
#print axioms _root_.MathFleet.W33.StarEnergy.minimum_energy_exchange_inequality
