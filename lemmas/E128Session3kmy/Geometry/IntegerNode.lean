import MeshNodes

/-! A finite certificate interface for an internal fan node. Every
arithmetic hypothesis is over integers and finite index types. -/
namespace W160IntegerNode
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160SpanBasis W160SpanIntegers W160MeshNodes

variable {X U H F : Type*} [Fintype X] [Fintype F]

noncomputable def space {n : ℕ} (vertex : U → X → ℤ) (b : Fin n → U) :
    Submodule ℝ (X → ℝ) := Submodule.span ℝ (Set.range fun i => point (vertex (b i)))

theorem terminal {n : ℕ} (vertex : U → X → ℤ) (rows : H → X → ℤ)
    (b : Fin n → U) (op : Fin n → H)
    (oppos : ∀ i, 0 < dot (vertex (b i)) (rows (op i)) ∧
      ∀ j, j ≠ i → dot (vertex (b j)) (rows (op i)) = 0)
    (w : X → ℝ) (hw : w ∈ space vertex b) (valid : ∀ h, 0 ≤ row w (point (rows h))) :
    Located (fun i => point (vertex i)) [List.ofFn b] w := by
  apply W160MeshNodes.leaf (fun i => point (vertex i)) b (fun i => form (point (rows (op i))))
      _ _ w hw (fun i => valid _)
  · intro i
    rw [real_dot]
    exact_mod_cast (oppos i).1
  · intro i j hj
    rw [real_dot, (oppos i).2 j hj]
    simp

theorem from_all_axes [DecidableEq X] (P : Submodule ℝ (X → ℝ))
    (test : ∀ i : X, point (fun x => if x=i then (1:ℤ) else 0) ∈ P)
    (w : X → ℝ) : w ∈ P := by
  have h : (∑ i, w i • point (fun x => if x=i then (1:ℤ) else 0)) ∈ P :=
    P.sum_mem fun i _ => P.smul_mem (w i) (test i)
  have he : (∑ i, w i • point (fun x => if x=i then (1:ℤ) else 0)) = w := by
    funext x
    simp [Finset.sum_apply, point, apply_ite, mul_ite]
  exact he ▸ h

theorem internal {n c m : ℕ} (vertex : U → X → ℤ) (rows : H → X → ℤ)
    (b : Fin n → U) (apex : U) (facet : F → H) (idx : F → Fin c)
    (cb : Fin c → Fin m → U) (families : Fin c → List (List U))
    (aDen : ℕ) (aNum : Fin n → ℤ)
    (aEq : 0<aDen ∧ ∀ x, (aDen:ℤ)*vertex apex x = ∑ i, aNum i*vertex (b i) x)
    (aPos : ∀ h, 0 ≤ dot (vertex apex) (rows h))
    (live : ∃ f, 0 < dot (vertex apex) (rows (facet f)))
    (dDen : H → ℕ) (dNum : H → F → ℕ)
    (dEq : ∀ h, 0<dDen h ∧ ∀ i, (dDen h : ℤ)*dot (vertex (b i)) (rows h) =
      ∑ f, (dNum h f : ℤ)*dot (vertex (b i)) (rows (facet f)))
    (kDen : Fin c → Fin n → ℕ) (kA : Fin c → Fin n → ℤ)
    (kNum : Fin c → Fin n → Fin m → ℤ)
    (kEq : ∀ j i, 0<kDen j i ∧ ∀ x,
      (kDen j i:ℤ)*vertex (b i) x = kA j i*vertex apex x +
        ∑ l, kNum j i l*vertex (cb j l) x)
    (kZero : ∀ f, 0 < dot (vertex apex) (rows (facet f)) →
      ∀ l, dot (vertex (cb (idx f) l)) (rows (facet f)) = 0)
    (subs : ∀ j w, w ∈ space vertex (cb j) → (∀ h, 0 ≤ row w (point (rows h))) →
      Located (fun i => point (vertex i)) (families j) w)
    (w : X → ℝ) (hw : w ∈ space vertex b) (valid : ∀ h, 0 ≤ row w (point (rows h))) :
    Located (fun i => point (vertex i)) (output apex families) w := by
  let cf := fun h f => (dNum h f : ℝ)/(dDen h : ℝ)
  have ha : point (vertex apex) ∈ space vertex b :=
    in_span (vertex apex) (fun i => vertex (b i)) aDen aNum aEq.1 aEq.2
  have haP h : 0 ≤ row (point (vertex apex)) (point (rows h)) := by
    change 0 ≤ form (point (rows h)) (point (vertex apex))
    rw [real_dot]
    exact_mod_cast aPos h
  obtain ⟨f, hf⟩ := live
  have ex : ∃ j, 0 < row (point (vertex apex)) (point (rows (facet j))) := by
    refine ⟨f, ?_⟩
    change 0 < form _ _
    rw [real_dot]
    exact_mod_cast hf
  have hn h f : 0 ≤ cf h f := div_nonneg (by positivity) (by positivity)
  have hdual (v : X → ℝ) (hv : v ∈ space vertex b) (h : H) :
      row v (point (rows h)) = ∑ f, cf h f * row v (point (rows (facet f))) :=
    dual_on_span (fun i => vertex (b i)) (rows h) (fun f => rows (facet f))
      (dDen h) (dNum h) (dEq h).1 (dEq h).2 v hv
  have hker (f : F) (hf : 0 < row (point (vertex apex)) (point (rows (facet f))))
      (z : X → ℝ) (hz : z ∈ space vertex b)
      (hz0 : row z (point (rows (facet f))) = 0) : z ∈ space vertex (cb (idx f)) := by
    let L := form (point (rows (facet f)))
    have hp : 0 < dot (vertex apex) (rows (facet f)) := by
      change 0 < form _ _ at hf
      rw [real_dot] at hf
      exact_mod_cast hf
    have H (i : Fin m) : L (point (vertex (cb (idx f) i))) = 0 := by
      change form _ _ = 0
      rw [real_dot, kZero f hp i]
      simp
    apply child_kernel (fun i => point (vertex (b i))) (point (vertex apex))
      (space vertex (cb (idx f))) L (ne_of_gt hf) _ _ z hz hz0
    · intro zv hzv
      exact measurements (fun i => point (vertex (cb (idx f) i))) L 0 H zv hzv
    · intro i
      exact apex_coordinates (vertex (b i)) (vertex apex)
        (fun j => vertex (cb (idx f) j)) (kDen (idx f) i) (kA (idx f) i)
        (kNum (idx f) i) (kEq (idx f) i).1 (kEq (idx f) i).2
  exact W160MeshNodes.branch (fun i => point (vertex i)) apex (fun h => point (rows h))
    facet idx (space vertex b) (fun j => space vertex (cb j)) families
    ha haP ex cf hn hdual hker subs w hw valid

end W160IntegerNode
