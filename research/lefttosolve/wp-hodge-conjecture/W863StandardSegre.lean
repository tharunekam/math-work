import W863FramePaths
import W863SegreAntidiagonal
import W863SegreCycles

/-! The standard union of coordinate Segre faces carries every smooth cycle class,
independently of the original cycle and of the flags used to move that cycle. -/

namespace W863StandardSegre

open OMA.S_wp_hodge_conjecture W863FlagData W863FlagGeometry W863LinearPlanes
open W863FrameAction W863FramePaths W863ProductDeformation W863ProductTransport
open W863SegreCycles W863SegreCalculus W863SegreAntidiagonal W863ProductCutoff

def support (n m k : ℕ) : Set (HSpace (dim n m)) :=
  ⋃ p : Face n m k, W863SegreProduct.image
    (projectivize (flagPlane p.val.1)) (projectivize (flagPlane p.val.2))

private theorem inverseFlag_one {n : ℕ} (h : (1 : Frame n).det ≠ 0) (i : Fin (n+1)) :
    inverseFlag 1 h i = flagPlane i := by
  ext z
  change (1 : Frame n).mulVec z ∈ flagPlane i ↔ z ∈ flagPlane i
  rw [Matrix.one_mulVec]

/-- The coordinate union has the explicit rank-one minors and high-entry equations
of the antidiagonal locus in the identity frames. -/
theorem support_eq_locus (n m k : ℕ) :
    support n m k = locus k ((1 : Frame n), (1 : Frame m)) := by
  have h : ((1 : Frame n), (1 : Frame m)) ∈ openFrames n m := ⟨by simp, by simp⟩
  rw [locus_eq_faces k _ h]
  simp only [support, inverseFlag_one]

theorem support_subset (n m k : ℕ) : support n m k ⊆ variety n m := by
  rw [support_eq_locus]
  exact locus_subset k _

theorem support_small (n m k : ℕ) : SmallSupport (dim n m) k (support n m k) := by
  rw [support_eq_locus]
  exact locus_small k _ ⟨by simp, by simp⟩

noncomputable def segre (n m : ℕ) : Board n m ≃ₜ variety n m :=
  W863SegreProduct.projectiveHomeomorph (⊤ : Submodule ℂ (Coordinates n))
    (⊤ : Submodule ℂ (Coordinates m))

theorem in_support {n m k : ℕ} (q : Board n m) (hq : q ∈ skeleton n m k) :
    (segre n m q).val ∈ support n m k := by
  obtain ⟨p, hx, hy⟩ := hq
  exact Set.mem_iUnion.mpr ⟨p, q.1.val, hx, q.2.val, hy, rfl⟩

private theorem action_congr {n : ℕ} {A B : Frame n} (eq : A = B) (hA : A.det ≠ 0)
    (hB : B.det ≠ 0) (x : Full n) : frameAction A hA x = frameAction B hB x := by
  subst B
  rfl

/-- The inverse-frame skeleton can be moved to the standard support. The entire
homotopy stays inside the same Segre variety as the input and output cycles. -/
theorem align {n m : ℕ} (k : ℕ) (A : Frames n m) (hA : A ∈ openFrames n m) :
    let U := ambientImage (embedding A hA) (skeleton n m k)
    ∃ r : C(U, support n m k),
      ContinuousMap.Homotopic (ContinuousMap.inclusion (image_subset (embedding A hA) (skeleton n m k)))
        ((ContinuousMap.inclusion (support_subset n m k)).comp r) := by
  let U := ambientImage (embedding A hA) (skeleton n m k)
  let inc := ContinuousMap.inclusion (image_subset (embedding A hA) (skeleton n m k))
  let S := segre n m
  let x (u : U) := S.symm (inc u)
  have cx : Continuous x := S.symm.continuous.comp inc.continuous
  let P := productAction A hA
  have face (u : U) : P (x u) ∈ skeleton n m k :=
    (mem_ambientImage_iff (embedding A hA) (skeleton n m k) (inc u)).mp u.property
  let r : C(U, support n m k) :=
    ⟨fun u => ⟨(S (P (x u))).val, in_support _ (face u)⟩,
      ((continuous_subtype_val.comp S.continuous).comp (P.continuous.comp cx)).subtype_mk _⟩
  obtain ⟨L, cL, L0, L1, hL⟩ := frame_path A.1 hA.1
  obtain ⟨R, cR, R0, R1, hR⟩ := frame_path A.2 hA.2
  let pair (tu : unitInterval × U) : Board n m :=
    (frameAction (L tu.1) (hL tu.1) (x tu.2).1, frameAction (R tu.1) (hR tu.1) (x tu.2).2)
  have cp : Continuous pair :=
    (continuous_varying_action (fun t : unitInterval × U => L t.1)
      (fun t => (x t.2).1) (cL.comp continuous_fst)
      (continuous_fst.comp (cx.comp continuous_snd)) (fun t => hL t.1)).prodMk
    (continuous_varying_action (fun t : unitInterval × U => R t.1)
      (fun t => (x t.2).2) (cR.comp continuous_fst)
      (continuous_snd.comp (cx.comp continuous_snd)) (fun t => hR t.1))
  have start (u : U) : pair (0,u) = x u := Prod.ext
    ((action_congr L0 (hL 0) (by simp) (x u).1).trans (identity_action _ _))
    ((action_congr R0 (hR 0) (by simp) (x u).2).trans (identity_action _ _))
  have finish (u : U) : pair (1,u) = P (x u) := Prod.ext
    (action_congr L1 (hL 1) hA.1 (x u).1) (action_congr R1 (hR 1) hA.2 (x u).2)
  refine ⟨r, ⟨{ toFun := fun tu => S (pair tu), continuous_toFun := S.continuous.comp cp,
    map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro u
    exact (congrArg S (start u)).trans (S.apply_symm_apply (inc u))
  · intro u
    exact congrArg S (finish u)

/-- One prescribed support works for every smooth cycle of degree 2k. -/
theorem fixed_support {n m : ℕ} (k : ℕ) (c : Chain (2*k) (HSpace (dim n m)))
    (hc : ChainIn (variety n m) c) (hs : IsSmoothChain c) (hz : IsCycle c) :
    ∃ a : Chain (2*k) (HSpace (dim n m)), ChainIn (support n m k) a ∧ IsCycle a ∧
      ∃ b : Chain (2*k+1) (HSpace (dim n m)), ChainIn (variety n m) b ∧
        boundary (2*k) b = c-a := by
  obtain ⟨A, hA, hg⟩ := chain_in_good c hc hs
  obtain ⟨u, hu, hzu, b, hb, eq⟩ :=
    product_representative k (2*k) (embedding A hA) c hg hz
  obtain ⟨r, hom⟩ := align k A hA
  obtain ⟨a, ha, hza, d, hd, eq'⟩ := W863DeformedSupport.representative_of_homotopy
    (image_subset (embedding A hA) (skeleton n m k)) (support_subset n m k) r hom (2*k) u hu hzu
  refine ⟨a, ha, hza, b+d, ?_, ?_⟩
  · exact (W863SupportClasses.mem_supportedChains _ _).mp
      ((W863SupportClasses.supportedChains _ _).add_mem
        ((W863SupportClasses.mem_supportedChains _ _).mpr hb)
        ((W863SupportClasses.mem_supportedChains _ _).mpr hd))
  · rw [map_add, eq, eq']
    abel

end W863StandardSegre
