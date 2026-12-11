import VegaDonors
import StarCore

set_option maxHeartbeats 0
set_option maxRecDepth 150000
noncomputable section
namespace W9061604StarBind
open W9061604VegaDonors W9061604Star W160VegaRounding
open scoped BigOperators

private def perm (k : Fin 4) (i : Fin 11) : Fin 14 :=
  ⟨(((#[#[1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13], #[7, 6, 4, 2, 1, 10, 9, 8, 13, 12, 11], #[1, 2, 4, 6, 7, 11, 12, 13, 8, 9, 10], #[7, 6, 4, 2, 1, 13, 12, 11, 10, 9, 8]] : Array (Array Nat))[k.val]!)[i.val]!) % 14, Nat.mod_lt _ (by decide)⟩
private def pick (k : Fin 4) (w : X → ℝ) : W := fun i => w (perm k i)
private def insert (k : Fin 4) (t : W) (j : X) : ℝ :=
  let a := ((#[#[0, 1, 2, 0, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11], #[0, 5, 4, 0, 3, 0, 2, 1, 8, 7, 6, 11, 10, 9], #[0, 1, 2, 0, 3, 0, 4, 5, 9, 10, 11, 6, 7, 8], #[0, 5, 4, 0, 3, 0, 2, 1, 11, 10, 9, 8, 7, 6]] : Array (Array Nat))[k.val]!)[j.val]!
  if a = 0 then 0 else t ⟨(a-1)%11,Nat.mod_lt _ (by decide)⟩
private def iset (k : Fin 4) (r : Fin 15) (j : X) : Bool :=
  ((((#[#[1296, 2384, 2496, 2752, 4544, 4614, 4738, 4800, 5126, 5376, 8710, 9222, 9236, 10256, 10752], #[1296, 9236, 9222, 8710, 5126, 4800, 4738, 4614, 4544, 5376, 2752, 2496, 2384, 10256, 10752], #[10256, 2384, 2496, 4544, 2752, 4614, 4738, 4800, 8710, 10752, 5126, 9222, 9236, 1296, 5376], #[10256, 9236, 9222, 5126, 8710, 4800, 4738, 4614, 2752, 10752, 4544, 2496, 2384, 1296, 5376]] : Array (Array Nat))[k.val]!)[r.val]!).testBit j.val)
private theorem iset_independent : ∀ (k : Fin 4) (r : Fin 15) (i j : X),
    iset k r i = true → iset k r j = true → ¬ donorRel false i j := by decide +kernel
private def indmass (r : Fin 15) (w : W) : ℝ :=
  match r.val with
  | 0 => (w 2 + (w 5 + w 7))
  | 1 => ((w 2 + w 3) + (w 5 + w 8))
  | 2 => ((w 3 + w 4) + (w 5 + w 8))
  | 3 => ((w 3 + w 4) + (w 6 + w 8))
  | 4 => ((w 3 + w 4) + (w 5 + w 9))
  | 5 => ((w 0 + w 1) + (w 6 + w 9))
  | 6 => ((w 0 + w 4) + (w 6 + w 9))
  | 7 => ((w 3 + w 4) + (w 6 + w 9))
  | 8 => ((w 0 + w 1) + (w 7 + w 9))
  | 9 => (w 5 + (w 7 + w 9))
  | 10 => ((w 0 + w 1) + (w 6 + w 10))
  | 11 => ((w 0 + w 1) + (w 7 + w 10))
  | 12 => ((w 1 + w 2) + (w 7 + w 10))
  | 13 => (w 2 + (w 8 + w 10))
  | _ => (w 6 + (w 8 + w 10))
private theorem indmass_eq (k : Fin 4) (r : Fin 15) (w : X → ℝ) :
    (∑ j, if iset k r j then w j else 0) = indmass r (pick k w) := by
  fin_cases k <;> fin_cases r <;> norm_num [Fin.sum_univ_succ, iset, indmass, pick, perm, Nat.testBit] <;> ring
private def origStar (j : X) : Bool := decide (j.val = 4 ∨ j.val = 9 ∨ j.val = 12)
private theorem seleq : ∀ j : X, selected (1 : Fin 4) j = origStar j := by decide +kernel
private theorem heavy_mass (w : X → ℝ) :
    (∑ j, if selected (1 : Fin 4) j then w j else 0) = w 4 + w 9 + w 12 := by
  simp_rw [seleq]
  norm_num [Fin.sum_univ_succ, origStar] <;> ring
private theorem sum14 (w : X → ℝ) : (∑ i, w i) = (((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 5 + w 6))) + ((w 7 + (w 8 + w 9)) + ((w 10 + w 11) + (w 12 + w 13)))) := by
  norm_num [Fin.sum_univ_succ] <;> ring
private theorem mass_pick (k : Fin 4) (w : X → ℝ) (hn : (∑ j, w j) = 1)
    (hz : ∀ j : X, occupied (1 : Fin 4) j = false → w j = 0) : mass (pick k w) = 1 := by
  have z0 : w 0 = 0 := hz _ (by decide +kernel)
  have z3 : w 3 = 0 := hz _ (by decide +kernel)
  have z5 : w 5 = 0 := hz _ (by decide +kernel)
  rw [sum14] at hn
  fin_cases k <;> norm_num [mass, pick, perm] <;> linarith only [hn,z0,z3,z5]
private theorem heavy_pick (k : Fin 4) (w : X → ℝ) :
    f26 (pick k w) = (w 4 + w 9 + w 12) - mass (pick k w)/2 := by
  fin_cases k <;> norm_num [f26, pick, perm, mass] <;> ring
private theorem mass_insert (k : Fin 4) (t : W) : (∑ j, insert k t j) = mass t := by
  rw [sum14]
  fin_cases k <;> norm_num [insert, mass] <;> ring
private theorem cap_insert (k : Fin 4) (w : X → ℝ) (hw : ∀ j, 0 ≤ w j) (t : W)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ pick k w i) : ∀ j, 0 ≤ insert k t j ∧ insert k t j ≤ w j := by
  intro j
  fin_cases k <;> fin_cases j
  · exact ⟨le_rfl,hw _⟩
  · exact ht 0
  · exact ht 1
  · exact ⟨le_rfl,hw _⟩
  · exact ht 2
  · exact ⟨le_rfl,hw _⟩
  · exact ht 3
  · exact ht 4
  · exact ht 5
  · exact ht 6
  · exact ht 7
  · exact ht 8
  · exact ht 9
  · exact ht 10
  · exact ⟨le_rfl,hw _⟩
  · exact ht 4
  · exact ht 3
  · exact ⟨le_rfl,hw _⟩
  · exact ht 2
  · exact ⟨le_rfl,hw _⟩
  · exact ht 1
  · exact ht 0
  · exact ht 7
  · exact ht 6
  · exact ht 5
  · exact ht 10
  · exact ht 9
  · exact ht 8
  · exact ⟨le_rfl,hw _⟩
  · exact ht 0
  · exact ht 1
  · exact ⟨le_rfl,hw _⟩
  · exact ht 2
  · exact ⟨le_rfl,hw _⟩
  · exact ht 3
  · exact ht 4
  · exact ht 8
  · exact ht 9
  · exact ht 10
  · exact ht 5
  · exact ht 6
  · exact ht 7
  · exact ⟨le_rfl,hw _⟩
  · exact ht 4
  · exact ht 3
  · exact ⟨le_rfl,hw _⟩
  · exact ht 2
  · exact ⟨le_rfl,hw _⟩
  · exact ht 1
  · exact ht 0
  · exact ht 10
  · exact ht 9
  · exact ht 8
  · exact ht 7
  · exact ht 6
  · exact ht 5
private def adjB (i j : X) : Bool := ((#[2360, 2416, 2528, 4801, 4739, 4615, 9230, 9244, 8711, 1336, 2752, 5127, 10296, 4544] : Array Nat)[i.val]!).testBit j.val
private theorem adj_iff : ∀ i j : X, donorRel false i j ↔ adjB i j = true := by decide +kernel
private theorem energy14 (t : X → ℝ) :
    W160Interpolation.edge (donorRel false) t t = 2 * (((((t 0 * t 3 + t 0 * t 4) + (t 0 * t 5 + t 0 * t 8)) + ((t 0 * t 11 + t 1 * t 4) + (t 1 * t 5 + t 1 * t 6))) + (((t 1 * t 8 + t 1 * t 11) + (t 2 * t 5 + t 2 * t 6)) + ((t 2 * t 7 + t 2 * t 8) + (t 2 * t 11 + (t 3 * t 6 + t 3 * t 7))))) + ((((t 3 * t 9 + t 3 * t 12) + (t 4 * t 7 + t 4 * t 9)) + ((t 4 * t 12 + t 5 * t 9) + (t 5 * t 12 + t 6 * t 10))) + (((t 6 * t 13 + t 7 * t 10) + (t 7 * t 13 + t 8 * t 9)) + ((t 8 * t 13 + t 9 * t 10) + (t 10 * t 11 + (t 11 * t 12 + t 12 * t 13)))))) := by
  unfold W160Interpolation.edge
  simp_rw [adj_iff]
  norm_num [Fin.sum_univ_succ, adjB, Nat.testBit] <;> ring
private theorem energy_insert (k : Fin 4) (t : W) :
    W160Interpolation.edge (donorRel false) (insert k t) (insert k t) = W9061604Star.energy t := by
  rw [energy14]
  fin_cases k <;> norm_num [insert, W9061604Star.energy] <;> ring

theorem star_sparse : SparseOn false (ImageRegion (1 : Fin 4)) := by
  intro w hw hn hind dom
  have order : ∃ k : Fin 4, 0 ≤ f27 (pick k w) ∧ 0 ≤ f28 (pick k w) := by
    by_cases a : w 12 ≤ w 9
    · by_cases b : w 10 ≤ w 8
      · exact ⟨0,sub_nonneg.mpr a,sub_nonneg.mpr b⟩
      · exact ⟨1,sub_nonneg.mpr a,sub_nonneg.mpr (le_of_not_ge b)⟩
    · by_cases b : w 13 ≤ w 11
      · exact ⟨2,sub_nonneg.mpr (le_of_not_ge a),sub_nonneg.mpr b⟩
      · exact ⟨3,sub_nonneg.mpr (le_of_not_ge a),sub_nonneg.mpr (le_of_not_ge b)⟩
  obtain ⟨k,h27,h28⟩ := order
  have hm := mass_pick k w hn dom.2
  have ip (r : Fin 15) : indmass r (pick k w) ≤ 2/5 := by
    rw [← indmass_eq]
    exact hind _ (iset_independent k r)
  have h11 : 0 ≤ f11 (pick k w) := by
    have hi := ip (0 : Fin 15)
    dsimp [indmass] at hi
    unfold f11
    rw [hm]
    linarith only [hi]
  have h12 : 0 ≤ f12 (pick k w) := by
    have hi := ip (1 : Fin 15)
    dsimp [indmass] at hi
    unfold f12
    rw [hm]
    linarith only [hi]
  have h13 : 0 ≤ f13 (pick k w) := by
    have hi := ip (2 : Fin 15)
    dsimp [indmass] at hi
    unfold f13
    rw [hm]
    linarith only [hi]
  have h14 : 0 ≤ f14 (pick k w) := by
    have hi := ip (3 : Fin 15)
    dsimp [indmass] at hi
    unfold f14
    rw [hm]
    linarith only [hi]
  have h15 : 0 ≤ f15 (pick k w) := by
    have hi := ip (4 : Fin 15)
    dsimp [indmass] at hi
    unfold f15
    rw [hm]
    linarith only [hi]
  have h16 : 0 ≤ f16 (pick k w) := by
    have hi := ip (5 : Fin 15)
    dsimp [indmass] at hi
    unfold f16
    rw [hm]
    linarith only [hi]
  have h17 : 0 ≤ f17 (pick k w) := by
    have hi := ip (6 : Fin 15)
    dsimp [indmass] at hi
    unfold f17
    rw [hm]
    linarith only [hi]
  have h18 : 0 ≤ f18 (pick k w) := by
    have hi := ip (7 : Fin 15)
    dsimp [indmass] at hi
    unfold f18
    rw [hm]
    linarith only [hi]
  have h19 : 0 ≤ f19 (pick k w) := by
    have hi := ip (8 : Fin 15)
    dsimp [indmass] at hi
    unfold f19
    rw [hm]
    linarith only [hi]
  have h20 : 0 ≤ f20 (pick k w) := by
    have hi := ip (9 : Fin 15)
    dsimp [indmass] at hi
    unfold f20
    rw [hm]
    linarith only [hi]
  have h21 : 0 ≤ f21 (pick k w) := by
    have hi := ip (10 : Fin 15)
    dsimp [indmass] at hi
    unfold f21
    rw [hm]
    linarith only [hi]
  have h22 : 0 ≤ f22 (pick k w) := by
    have hi := ip (11 : Fin 15)
    dsimp [indmass] at hi
    unfold f22
    rw [hm]
    linarith only [hi]
  have h23 : 0 ≤ f23 (pick k w) := by
    have hi := ip (12 : Fin 15)
    dsimp [indmass] at hi
    unfold f23
    rw [hm]
    linarith only [hi]
  have h24 : 0 ≤ f24 (pick k w) := by
    have hi := ip (13 : Fin 15)
    dsimp [indmass] at hi
    unfold f24
    rw [hm]
    linarith only [hi]
  have h25 : 0 ≤ f25 (pick k w) := by
    have hi := ip (14 : Fin 15)
    dsimp [indmass] at hi
    unfold f25
    rw [hm]
    linarith only [hi]
  have h26 : 0 ≤ f26 (pick k w) := by
    have hh : (1/2 : ℝ) < w 4 + w 9 + w 12 := by
      simpa only [Heavy,heavy_mass] using dom.1
    rw [heavy_pick,hm]
    linarith only [hh]
  obtain ⟨t,ht,tm,te⟩ := ordered_sparse (pick k w) (fun i => hw _) h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  refine ⟨insert k t,cap_insert k w hw t ht,?_,?_⟩
  · rw [mass_insert,tm,hm]
  · rw [energy_insert]
    simpa [hm] using te

theorem mask_of_star_rows (k : Fin 13) (hk : rowDomain k = (1 : Fin 4)) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hheavy : 1/2 < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i → active k i = true) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧ 25 * W160VegaRounding.energy (choose w I j) ≤ 1 := by
  have target : SparseOn (secondDonor k) (ImageRegion (rowDomain k)) := by
    unfold secondDonor
    rw [hk]
    exact star_sparse
  exact mask_of_support_hom (secondDonor k) (ImageRegion (rowDomain k)) target (image k) w hw hn hind
    ⟨lt_of_lt_of_le hheavy (push_core_mass k w hw support), push_zero_off_image k w hw support⟩
    (fun i j edge hi hj => preserves_edges k i j (support i hi) (support j hj) edge)
#print axioms star_sparse
#print axioms mask_of_star_rows
end W9061604StarBind
