import ConeCovers
import IntegerNode

/-! Match all labelled output lists to original simplex IDs and convert the
unnormalized integral coordinates of mass 60 to real weight vectors of mass one. -/
namespace W160RouterFinal

open scoped BigOperators
open W160FaceFan W160MeshNodes W160SpanIntegers

def links {U K : Type*} [DecidableEq U] {n : ℕ} (archived : K → Fin n → U) :
    List (List U) → List K → Bool
  | [], [] => true
  | vs :: rest, k :: ks =>
      vs.all (fun u => decide (u ∈ List.ofFn (archived k))) && links archived rest ks
  | _, _ => false

theorem links_sound {U K : Type*} [DecidableEq U] {n : ℕ} (archived : K → Fin n → U)
    (out : List (List U)) (ks : List K) (h : links archived out ks = true) :
    ∀ vs ∈ out, ∃ k : K, ∀ u ∈ vs, u ∈ List.ofFn (archived k) := by
  induction out generalizing ks with
  | nil => simp
  | cons ys rest ih =>
    cases ks with
    | nil => simp [links] at h
    | cons k ks =>
      have hh : (∀ u ∈ ys, u ∈ List.ofFn (archived k)) ∧ links archived rest ks = true := by
        simpa [links] using h
      intro vs hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨k, hh.1⟩
      · exact ih ks hh.2 vs hv

noncomputable def normalized {X : Type*} (v : X → ℝ) : X → ℝ := fun x => v x / 60

theorem scale_generators {X : Type*} {vs : List (X → ℝ)} {w : X → ℝ} (h : Cone X vs w) :
    Cone X (vs.map normalized) w := by
  induction h with
  | nil => exact Cone.nil
  | @cons vs z v t ht _ ih =>
    have he : (fun i => (t * 60) * normalized v i + z i) = (fun i => t * v i + z i) := by
      funext i
      dsimp [normalized]
      ring
    exact he ▸ Cone.cons (normalized v) (t * 60) (mul_nonneg ht (by norm_num)) ih

theorem finish {U X K : Type*} [DecidableEq U] [Fintype X] {n : ℕ}
    (vertices : U → X → ℤ) (archived : K → Fin n → U)
    (mass : ∀ i, (∑ x, vertices i x) = 60) {out : List (List U)} {ks : List K}
    (verified : links archived out ks = true)
    (w : X → ℝ) (unit : (∑ x, w x) = 1)
    (loc : Located (fun i => point (vertices i)) out w) :
    ∃ k, W160Subdivision.Covers (fun j x => (vertices (archived k j) x : ℝ)/60) w := by
  classical
  obtain ⟨ids, hi, cone⟩ := loc
  obtain ⟨k, hk⟩ := links_sound archived out ks verified ids hi
  refine ⟨k, covers_of_cone (fun j x => (vertices (archived k j) x : ℝ)/60) ?_ unit
    (scale_generators cone) ?_⟩
  · intro j
    rw [← Finset.sum_div]
    have hm : (∑ x, (vertices (archived k j) x : ℝ)) = 60 := by
      exact_mod_cast mass (archived k j)
    rw [hm]
    norm_num
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    obtain ⟨id, hid, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (hk id hid)
    exact ⟨j, congrArg (fun u x => (vertices u x : ℝ) / 60) hj⟩

end W160RouterFinal
