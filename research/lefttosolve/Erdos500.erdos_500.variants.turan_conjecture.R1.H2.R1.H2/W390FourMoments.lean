import W390AcceptedRestricted
import W390FaceLaw

/-! Exact first and second binomial moments of a four-slot pullback. -/

noncomputable section

namespace W390FourMoments

open W251Density W251Limit W251Sampling W251LocalEnergy W251SlotProducts

/-- A pair's completion density, including its two diagonal choices. -/
def codegreeMean {n : ℕ} (G : Finset (Finset (Fin n))) (a b : Fin n) : ℝ :=
  mean (fun c => (hostEdge G a b c : ℝ))

def codegreeSquare {n : ℕ} (G : Finset (Finset (Fin n))) : ℝ :=
  mean (fun p : Fin n × Fin n => (codegreeMean G p.1 p.2)^2)

private theorem prodMean {α β : Type*} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    mean g = mean (fun a => mean (fun b => g (a,b))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← Finset.sum_mul]
  ring

private theorem equiMean {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) : mean (fun x => g (e x)) = mean g := by
  unfold mean
  rw [e.sum_comp g, Fintype.card_congr e]

private def coordinates (V : Type*) : (Fin 4 → V) ≃ (V × V) × (V × V) where
  toFun s := ((s 0, s 1), (s 2, s 3))
  invFun z := ![z.1.1, z.1.2, z.2.1, z.2.2]
  left_inv s := by funext i; fin_cases i <;> rfl
  right_inv := by rintro ⟨⟨a,b⟩,c,d⟩; rfl

private def face : Fin 4 → Finset (Fin 4) :=
  ![{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}]

private def faceNat {n : ℕ} (G : Finset (Finset (Fin n))) (i : Fin 4)
    (s : Fin 4 → Fin n) : ℕ :=
  if (face i).image s ∈ G then 1 else 0

private def value {n : ℕ} (G : Finset (Finset (Fin n))) (i : Fin 4)
    (s : Fin 4 → Fin n) : ℝ := faceNat G i s

private theorem count_faces {n : ℕ} (G : Finset (Finset (Fin n))) (s : Fin 4 → Fin n) :
    (W390Clone.pull s G).card = faceNat G 0 s + faceNat G 1 s +
      faceNat G 2 s + faceNat G 3 s := by
  have full : (W390Clone.pull s G).hypergraphInduce Finset.univ = W390Clone.pull s G :=
    Finset.filter_eq_self.mpr (fun _ _ => Finset.subset_univ _)
  have h := W390FaceLaw.pull_four_count G s
  rw [full] at h
  have bit (a b c : Fin 4) : (W390FaceLaw.bit G (s a) (s b) (s c) : ℕ) =
      (if ({a,b,c} : Finset (Fin 4)).image s ∈ G then 1 else 0) := by
    simp only [Finset.image_insert, Finset.image_singleton]
    by_cases he : ({s a, s b, s c} : Finset (Fin n)) ∈ G <;> simp [W390FaceLaw.bit, he]
  rw [bit 0 1 2, bit 0 1 3, bit 0 2 3, bit 1 2 3] at h
  exact h

private theorem count_pairs {n : ℕ} (G : Finset (Finset (Fin n))) (s : Fin 4 → Fin n) :
    (W390Clone.pull s G).card.choose 2 =
      faceNat G 0 s * faceNat G 1 s + faceNat G 0 s * faceNat G 2 s +
      faceNat G 0 s * faceNat G 3 s + faceNat G 1 s * faceNat G 2 s +
      faceNat G 1 s * faceNat G 3 s + faceNat G 2 s * faceNat G 3 s := by
  let x (i : Fin 4) : Fin 2 := ⟨faceNat G i s, by unfold faceNat; split <;> decide⟩
  have bits : ∀ a b c d : Fin 2, ((a : ℕ) + b + c + d).choose 2 =
      (a : ℕ)*b + (a : ℕ)*c + (a : ℕ)*d + (b : ℕ)*c + (b : ℕ)*d + (c : ℕ)*d := by
    decide +kernel
  rw [count_faces]
  exact bits (x 0) (x 1) (x 2) (x 3)

private def order (t : Fin 7) : Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![0,2,1,3], ![1,2,0,3], ![0,3,1,2],
    ![1,3,0,2], ![2,3,0,1], ![1,2,3,0]] t

private def inverse (t : Fin 7) : Fin 4 → Fin 4 :=
  ![![0,1,2,3], ![0,2,1,3], ![2,0,1,3], ![0,2,3,1],
    ![2,0,3,1], ![2,3,0,1], ![3,0,1,2]] t

private def perm (t : Fin 7) : Equiv.Perm (Fin 4) where
  toFun := order t
  invFun := inverse t
  left_inv := (by decide : ∀ j x, inverse j (order j x) = x) t
  right_inv := (by decide : ∀ j x, order j (inverse j x) = x) t

private def left : Fin 7 → Fin 4 := ![0,0,0,1,1,2,3]
private def right : Fin 7 → Fin 4 := ![1,2,3,2,3,3,0]

private theorem images : ∀ t : Fin 7,
    (face 0).image (order t) = face (left t) ∧
    (face 1).image (order t) = face (right t) := by decide +kernel

private theorem perm_value {n : ℕ} (G : Finset (Finset (Fin n))) (s : Fin 4 → Fin n)
    (t : Fin 7) (i a : Fin 4) (img : (face i).image (order t) = face a) :
    value G i (s ∘ perm t) = value G a s := by
  have he : (face i).image (s ∘ order t) = (face a).image s := by
    simp only [← img, Finset.image_image, Function.comp_def]
  exact congrArg (fun u : Finset (Fin n) => ((if u ∈ G then 1 else 0 : ℕ) : ℝ)) he

private theorem perm_mean {n : ℕ} (t : Fin 7) (w : (Fin 4 → Fin n) → ℝ) :
    mean (fun s => w (s ∘ perm t)) = mean w :=
  congrArg (fun z : ℝ => z / (Fintype.card (Fin 4 → Fin n) : ℝ))
    (W251Symmetry.sum_relabel w (perm t))

private theorem first_value {n : ℕ} (G : Finset (Finset (Fin n))) (s : Fin 4 → Fin n) :
    value G 0 s = (hostEdge G (s 0) (s 1) (s 2) : ℝ) := by
  change ((if ({0,1,2} : Finset (Fin 4)).image s ∈ G then 1 else 0 : ℕ) : ℝ) = _
  simp only [Finset.image_insert, Finset.image_singleton, hostEdge]

private theorem second_value {n : ℕ} (G : Finset (Finset (Fin n))) (s : Fin 4 → Fin n) :
    value G 1 s = (hostEdge G (s 0) (s 1) (s 3) : ℝ) := by
  change ((if ({0,1,3} : Finset (Fin 4)).image s ∈ G then 1 else 0 : ℕ) : ℝ) = _
  simp only [Finset.image_insert, Finset.image_singleton, hostEdge]

private theorem mean_codegree {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    mean (fun p : Fin n × Fin n => codegreeMean G p.1 p.2) = orderedEdgeProbability G := by
  rw [← rooted_host_edge_mean G hG, prodMean (fun p : Fin n × Fin n => codegreeMean G p.1 p.2)]
  apply congrArg mean
  funext a
  exact (prodMean (fun yz : Fin n × Fin n => (hostEdge G a yz.1 yz.2 : ℝ))).symm

private theorem base_first {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) : mean (value G 0) = orderedEdgeProbability G := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w := fun z : (Fin n × Fin n) × (Fin n × Fin n) =>
    (hostEdge G z.1.1 z.1.2 z.2.1 : ℝ)
  have h : value G 0 = fun s => w (coordinates (Fin n) s) := funext (first_value G)
  rw [h, equiMean, prodMean w, ← mean_codegree G hG]
  apply congrArg mean
  funext p
  change mean (fun z : Fin n × Fin n => (hostEdge G p.1 p.2 z.1 : ℝ)) = codegreeMean G p.1 p.2
  rw [prodMean]
  simp only [mean_const, codegreeMean]

private theorem base_pair {n : ℕ} (G : Finset (Finset (Fin n))) :
    mean (fun s => value G 0 s * value G 1 s) = codegreeSquare G := by
  let w := fun z : (Fin n × Fin n) × (Fin n × Fin n) =>
    (hostEdge G z.1.1 z.1.2 z.2.1 : ℝ) * (hostEdge G z.1.1 z.1.2 z.2.2 : ℝ)
  have h : (fun s => value G 0 s * value G 1 s) =
      fun s => w (coordinates (Fin n) s) := by
    funext s
    change _ = (hostEdge G (s 0) (s 1) (s 2) : ℝ) * (hostEdge G (s 0) (s 1) (s 3) : ℝ)
    rw [first_value, second_value]
  rw [h, equiMean, prodMean w]
  apply congrArg mean
  funext p
  let f := fun z : Fin n => (hostEdge G p.1 p.2 z : ℝ)
  change mean (fun z : Fin n × Fin n => f z.1 * f z.2) = (mean f)^2
  rw [prodMean]
  simp only [mean_scale, mean_scale_right, pow_two]

/-- Each of the four labeled faces has ordered edge probability as its mean. -/
theorem mean_face_count {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    extensionAverage 4 n (fun s => ((W390Clone.pull s G).card : ℝ)) =
      4 * orderedEdgeProbability G := by
  have orbit (t : Fin 7) : mean (value G (left t)) = orderedEdgeProbability G := by
    have h : (fun s => value G 0 (s ∘ perm t)) = value G (left t) :=
      funext (fun s => perm_value G s t 0 _ (images t).1)
    rw [← h, perm_mean, base_first hn G hG]
  have eq : (fun s : Fin 4 → Fin n => ((W390Clone.pull s G).card : ℝ)) =
      fun s => value G 0 s + value G 1 s + value G 2 s + value G 3 s := by
    funext s
    simp only [count_faces, value, Nat.cast_add]
  rw [extensionAverage_eq_mean, eq, mean_add, mean_add, mean_add]
  rw [show mean (value G 0) = _ from orbit 0, show mean (value G 1) = _ from orbit 3,
    show mean (value G 2) = _ from orbit 5, show mean (value G 3) = _ from orbit 6]
  ring

/-- A pair of labeled faces shares two slots. Conditional on those slots, its
two completions are independent, even when some of the four labels coincide. -/
theorem mean_face_pairs {n : ℕ} (G : Finset (Finset (Fin n))) :
    extensionAverage 4 n (fun s => ((W390Clone.pull s G).card.choose 2 : ℝ)) =
      6 * codegreeSquare G := by
  let P := fun i j : Fin 4 => mean (fun s => value G i s * value G j s)
  have orbit (t : Fin 7) : P (left t) (right t) = codegreeSquare G := by
    have h : (fun s => value G 0 (s ∘ perm t) * value G 1 (s ∘ perm t)) =
        fun s => value G (left t) s * value G (right t) s := by
      funext s
      rw [perm_value G s t 0 _ (images t).1, perm_value G s t 1 _ (images t).2]
    calc
      _ = mean (fun s => value G 0 (s ∘ perm t) * value G 1 (s ∘ perm t)) :=
        congrArg mean h.symm
      _ = P 0 1 := perm_mean t (fun s => value G 0 s * value G 1 s)
      _ = _ := base_pair G
  have eq : (fun s : Fin 4 → Fin n => ((W390Clone.pull s G).card.choose 2 : ℝ)) =
      fun s => value G 0 s * value G 1 s + value G 0 s * value G 2 s +
        value G 0 s * value G 3 s + value G 1 s * value G 2 s +
        value G 1 s * value G 3 s + value G 2 s * value G 3 s := by
    funext s
    simp only [count_pairs, value, Nat.cast_add, Nat.cast_mul]
  rw [extensionAverage_eq_mean, eq]
  simp only [mean_add]
  change P 0 1 + P 0 2 + P 0 3 + P 1 2 + P 1 3 + P 2 3 = _
  rw [show P 0 1 = _ from orbit 0, show P 0 2 = _ from orbit 1, show P 0 3 = _ from orbit 2,
    show P 1 2 = _ from orbit 3, show P 1 3 = _ from orbit 4, show P 2 3 = _ from orbit 5]
  ring

/-- Variance nonnegativity for the codegree of an ordered pair. -/
theorem codegree_square_ge {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    (orderedEdgeProbability G)^2 ≤ codegreeSquare G := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f := fun p : Fin n × Fin n => codegreeMean G p.1 p.2
  have z := mean_nonneg (fun p => (f p - mean f)^2) (fun p => sq_nonneg _)
  have eq : (fun p => (f p - mean f)^2) =
      fun p => (f p)^2 - (2 * mean f) * f p + (mean f)^2 := by
    funext p
    ring
  rw [eq, mean_add, mean_sub, mean_scale, mean_const] at z
  have hf : mean f = orderedEdgeProbability G := mean_codegree G hG
  rw [← hf]
  change (mean f)^2 ≤ mean (fun p => (f p)^2)
  nlinarith only [z]

end W390FourMoments
