import CanonicalForms
import GraphMatrixBridge

/-!
# Cell 2, terminal certificate 111

The coefficient check below verifies a sparse half using endpoint mask 4396,
partial vertex 4, 68 nonnegative products and 4 squares. The first
38 forms follow from the exact upstream hypotheses. The other eleven are the
explicit regional hypotheses; this is one terminal case, not a full cell cover.
Original coefficient packet SHA256: 81a840bf310f34439387c7872911d79cde8eb549856d86bf131fd0e25ba9fc34.
-/

namespace W22Vega13.Cell2Leaf111

open QuadraticCertificate
open GraphMatrixBridge

def extra : Fin 11 → Linear 13 :=
  ![![1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1],
    ![-1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1],
    ![1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1],
    ![1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1],
    ![-1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1],
    ![1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1],
    ![-39, -39, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
    ![-39, 11, 11, 11, -39, 11, 11, 11, 11, 11, 11, 11, 11],
    ![11, -39, -39, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
    ![1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1],
    ![11, 11, 11, -39, -39, 11, 11, 11, 11, 11, 11, 11, 11]]

def forms (i : Fin 49) : Linear 13 :=
  if h : i.val < 38 then CanonicalForms.literalForms ⟨i.val, h⟩
  else extra ⟨i.val - 38, by omega⟩

def full : Finset Vertex := {p 2, p 3, t 0, t 3, t 7}
def partialV : Vertex := p 4

def products : List (ProductTerm 49) :=
  [(3736, 7, 39),
   (51200, 12, 35),
   (527, 13, 37),
   (124, 13, 45),
   (1557, 15, 37),
   (1073, 15, 39),
   (102, 15, 45),
   (117, 15, 46),
   (137, 15, 48),
   (46, 16, 46),
   (78, 16, 48),
   (284, 17, 34),
   (463, 17, 47),
   (1643, 19, 37),
   (4, 19, 45),
   (837, 21, 37),
   (11, 21, 45),
   (412, 21, 47),
   (51, 22, 47),
   (540, 23, 34),
   (1686, 23, 37),
   (3733, 24, 34),
   (1625, 24, 36),
   (714, 24, 37),
   (98, 24, 45),
   (50, 24, 46),
   (2285, 24, 47),
   (91, 25, 45),
   (204, 25, 46),
   (25, 26, 45),
   (31, 26, 46),
   (7253, 27, 34),
   (8531, 27, 36),
   (219, 27, 45),
   (149, 27, 46),
   (2652, 27, 47),
   (737, 28, 34),
   (1783, 29, 37),
   (747, 29, 39),
   (144, 29, 46),
   (3749, 30, 34),
   (862, 30, 36),
   (1660, 30, 37),
   (747, 30, 39),
   (2239, 30, 47),
   (2689, 31, 36),
   (3536, 32, 34),
   (1625, 32, 36),
   (215, 32, 45),
   (140, 32, 46),
   (2285, 32, 47),
   (617, 33, 37),
   (9254, 34, 35),
   (711, 34, 40),
   (151, 34, 48),
   (19171, 35, 36),
   (1036, 36, 38),
   (718, 36, 44),
   (179, 36, 48),
   (2016, 37, 42),
   (125, 37, 44),
   (54, 38, 46),
   (42, 39, 44),
   (129, 41, 45),
   (165, 41, 46),
   (16, 43, 45),
   (22, 44, 47),
   (722, 47, 48)]
def squares : List (SquareTerm 13) :=
  [(1827, ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1]),
   (11536, ![0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (3279, ![1, 1, -4, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1]),
   (4857, ![1, 1, -1, -1, 3, -1, -1, -1, -1, -1, -1, -1, -1])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem coefficient_check :
    check (scale 2048 (endpoint full partialV)) forms products squares 0 (fun _ _ => 0) = true := by
  decide +kernel

theorem lower_eq : ∀ i, forms 41 i = gap full i := by decide +kernel

theorem upper_eq : ∀ i, forms 39 i = negLinear (gap (insert partialV full)) i := by decide +kernel

theorem forms_nonnegative (w : Vertex → ℝ) (hw : Admissible w)
    (hregion : ∀ i, 0 ≤ evalLinear (extra i) (coordinates w)) :
    ∀ i, 0 ≤ evalLinear (forms i) (coordinates w) := by
  intro i
  unfold forms
  split_ifs with h
  · exact (CanonicalForms.raw_holds w hw ⟨i.val, h⟩).nonneg
  · exact hregion _

theorem sparse_half (w : Vertex → ℝ) (hw : Admissible w)
    (hregion : ∀ i, 0 ≤ evalLinear (extra i) (coordinates w)) : SparseHalf w := by
  have hf := forms_nonnegative w hw hregion
  have hz : 0 ≤ eval (fun _ _ : Fin 13 => (0 : ℤ)) (coordinates w) := by simp [eval]
  have hc := check_sound (scale 2048 (endpoint full partialV)) forms products squares 0
    (fun _ _ => 0) (coordinates w) (fun i => hw.nonneg _) hf hz coefficient_check
  rw [eval_scale, eval_endpoint] at hc
  have hm : 0 ≤ endpointMargin w full partialV := by
    exact nonneg_of_mul_nonneg_right hc (by norm_num)
  have ha := hf 41
  rw [funext lower_eq, eval_gap] at ha
  have hb := hf 39
  have hv : partialV ∉ full := by decide
  rw [funext upper_eq, evalLinear_neg, eval_gap, Finset.sum_insert hv] at hb
  exact sparse_half_of_certificate w hw ⟨full, partialV, hv, ha, by linarith, hm⟩

#print axioms coefficient_check
#print axioms sparse_half


/-- The five outer cell conditions and the four actual branch comparisons on
the path to node 111. Strict branch conditions may be weakened here. -/
def branchForms : Fin 9 → Linear 13 :=
  ![![-39, -39, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
    ![-39, 11, 11, 11, -39, 11, 11, 11, 11, 11, 11, 11, 11],
    ![11, -39, -39, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11],
    ![1, 1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1],
    ![11, 11, 11, -39, -39, 11, 11, 11, 11, 11, 11, 11, 11],
    ![-1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1],
    ![1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, -1],
    ![1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1],
    ![-1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1]]

def inputConstraint (i : Fin 47) : Constraint 13 :=
  if h : i.val < 38 then CanonicalForms.raw ⟨i.val, h⟩
  else ⟨branchForms ⟨i.val - 38, by omega⟩, false⟩

def selectors : Fin 11 → List (ℕ × Fin 47) :=
  ![[(1, 45)],
    [(1, 43)],
    [(1, 44)],
    [(2, 7), (2, 10), (2, 11), (1, 41)],
    [(1, 46)],
    [(2, 11), (1, 41)],
    [(1, 38)],
    [(1, 39)],
    [(1, 40)],
    [(1, 41)],
    [(1, 42)]]

def witness (i : Fin 11) : List (ℕ × Constraint 13) :=
  (selectors i).map fun t => (t.1, inputConstraint t.2)

set_option maxRecDepth 100000 in
theorem implication_identity : ∀ i j, extra i j = linearCombination (witness i) j := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem sparse_half_on_branch (w : Vertex → ℝ) (hw : Admissible w)
    (hbranch : ∀ i, 0 ≤ evalLinear (branchForms i) (coordinates w)) : SparseHalf w := by
  have hi (k : Fin 47) : 0 ≤ evalLinear (inputConstraint k).form (coordinates w) := by
    unfold inputConstraint
    split_ifs with h
    · exact (CanonicalForms.raw_holds w hw ⟨k.val, h⟩).nonneg
    · exact hbranch ⟨k.val - 38, by omega⟩
  apply sparse_half w hw
  intro i
  rw [show extra i = linearCombination (witness i) from funext (implication_identity i),
    evalLinear_combination]
  apply List.sum_nonneg
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  exact mul_nonneg (Nat.cast_nonneg _) (hi u.2)

#print axioms implication_identity
#print axioms sparse_half_on_branch

end W22Vega13.Cell2Leaf111
