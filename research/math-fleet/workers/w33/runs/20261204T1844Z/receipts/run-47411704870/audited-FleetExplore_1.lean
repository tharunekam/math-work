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
#print "FLEET_AUDIT_c3c15d224bb477a165c351a916881740"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_adj_center
#print "FLEET_AUDIT_0878ac5d544b05f0c56167151c4ecad6"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_adj_of_ne
#print "FLEET_AUDIT_b7eb815f30a2f756f8be0a16bf68f6fc"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_le_of
#print "FLEET_AUDIT_dcda988f7af50b52daff3673a1147809"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_c4_free_iff
#print "FLEET_AUDIT_0585de1d0c9841e68030c3216084c0fd"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_outsideEdges
#print "FLEET_AUDIT_d4802651a0cf78a3ebc9bc32a0d1f966"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_edgeCard_le_iff
#print "FLEET_AUDIT_e21ce35ef84d57c27885577b079beefe"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_degree_center
#print "FLEET_AUDIT_bc06b15c5d3bf4ccda81f825c44da72d"
#print axioms _root_.MathFleet.W33.StarReplacement.replaceStar_edgeCard_le_iff_card
