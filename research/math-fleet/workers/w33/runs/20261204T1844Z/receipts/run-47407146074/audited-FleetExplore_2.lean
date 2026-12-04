import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Coordinate faces characterize four-cycles in cube subgraphs

This research helper supplies the converse to the canonical reduction's
`no_square_of_c4_free`. It uses only the already proved flip interface, and
does not use the remaining Erdős 86 reduction hypotheses.
-/

open SimpleGraph

namespace MathFleet.W33.CubeBridge

abbrev flip {n : ℕ} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update v i (!v i)

lemma cube_common_neighbor {n : ℕ} (v w : Fin n → Bool) {i j : Fin n}
    (hij : i ≠ j) (hw : w ≠ v)
    (hi : (hypercube n).Adj (flip v i) w)
    (hj : (hypercube n).Adj (flip v j) w) :
    w = flip (flip v i) j := by
  obtain ⟨k, hk⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp hi
  obtain ⟨l, hl⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp hj
  change w = flip (flip v i) k at hk
  change w = flip (flip v j) l at hl
  have hlj : l ≠ j := by
    intro h
    subst l
    apply hw
    simpa only [flip, OMA.R_Erdos86_erdos_86_R2.flip_invol] using hl
  have hkj : k = j := by
    by_contra hkj
    have hjk : j ≠ k := fun h => hkj h.symm
    have h := congrFun (hk.symm.trans hl) j
    simp [flip, Function.update_of_ne hij.symm,
      Function.update_of_ne hjk, Function.update_of_ne hlj.symm] at h
  simpa only [hkj] using hk

lemma c4_free_of_no_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n)
    (hface : ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
      ¬ (H.Adj v (flip v i) ∧
        H.Adj (flip v i) (flip (flip v i) j) ∧
        H.Adj (flip (flip v i) j) (flip v j) ∧
        H.Adj (flip v j) v)) :
    ¬ cycleGraph 4 ⊑ H := by
  rintro ⟨f⟩
  have e01 : H.Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (0 : Fin 4) 1)
  have e12 : H.Adj (f 1) (f 2) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (1 : Fin 4) 2)
  have e23 : H.Adj (f 2) (f 3) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (2 : Fin 4) 3)
  have e30 : H.Adj (f 3) (f 0) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (3 : Fin 4) 0)
  obtain ⟨i, hi⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hH e01)
  obtain ⟨j, hj⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hH e30.symm)
  change f 1 = flip (f 0) i at hi
  change f 3 = flip (f 0) j at hj
  have hij : i ≠ j := by
    intro h
    have h13 : f (1 : Fin 4) = f 3 := by simpa only [hi, hj, h]
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h13)
  have h20 : f (2 : Fin 4) ≠ f 0 := by
    intro h
    exact (by decide : (2 : Fin 4) ≠ 0) (f.injective h)
  have h2 : f 2 = flip (flip (f 0) i) j :=
    cube_common_neighbor (f 0) (f 2) hij h20
      (by simpa only [hi] using hH e12)
      (by simpa only [hj] using hH e23.symm)
  apply hface (f 0) i j hij
  exact ⟨by simpa only [hi] using e01,
    by simpa only [hi, h2] using e12,
    by simpa only [h2, hj] using e23,
    by simpa only [hj] using e30⟩

lemma c4_free_iff_no_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) :
    (¬ cycleGraph 4 ⊑ H) ↔
      ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
        ¬ (H.Adj v (flip v i) ∧
          H.Adj (flip v i) (flip (flip v i) j) ∧
          H.Adj (flip (flip v i) j) (flip v j) ∧
          H.Adj (flip v j) v) := by
  constructor
  · intro hfree v i j hij
    exact OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free H hfree v hij
  · exact c4_free_of_no_square H hH

end MathFleet.W33.CubeBridge
#print "FLEET_AUDIT_9874400523395eea704648f15341ec73"
#print axioms _root_.MathFleet.W33.CubeBridge.cube_common_neighbor
#print "FLEET_AUDIT_eabc066fadec43e0fb924731cae3272c"
#print axioms _root_.MathFleet.W33.CubeBridge.c4_free_of_no_square
#print "FLEET_AUDIT_c1ffb93b81fe61bc1c1eb1d9d1121f72"
#print axioms _root_.MathFleet.W33.CubeBridge.c4_free_iff_no_square
