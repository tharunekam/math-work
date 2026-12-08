import Mathlib

namespace OMA.OriginalMultiaffine
open Finset
open scoped BigOperators

variable {K I J O : Type*} [CommRing K] [Fintype I] [Fintype J]

noncomputable def evaluate (c : Finset I → K) (x : I → K) : K :=
  ∑ S : Finset I, c S*(∏ i ∈ S, x i)

/-- Collect repeated genuine masks before choosing a point. The resulting
coefficient table therefore works at every original coordinate tuple. -/
theorem collect_masks {A : Type*} [Fintype A] (mask : A → Finset I) (weight : A → K) :
    ∃ c : Finset I → K, ∀ x : I → K,
      evaluate c x = ∑ a, weight a*(∏ i ∈ mask a, x i) := by
  classical
  let c (S : Finset I) := ∑ a, if mask a=S then weight a else 0
  refine ⟨c, ?_⟩
  intro x
  unfold evaluate
  simp only [c, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (mask a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem lift_axes (e : J ↪ I) (c : Finset J → K) :
    ∃ C : Finset I → K, ∀ x, evaluate C x = evaluate c (fun j => x (e j)) := by
  classical
  obtain ⟨C, eq⟩ := collect_masks (fun S : Finset J => S.map e) c
  exact ⟨C, fun x => by simpa only [Finset.prod_map, evaluate] using eq x⟩

/-- Multiplying a lower-face model by an omitted original coordinate
preserves multiaffinity because that coordinate occurs in none of its masks. -/
theorem lift_times_missing [DecidableEq I] (e : J ↪ I) (v : I) (absent : ∀ j, e j ≠ v)
    (c : Finset J → K) :
    ∃ C : Finset I → K, ∀ x, evaluate C x = x v*evaluate c (fun j => x (e j)) := by
  classical
  obtain ⟨C, eq⟩ := collect_masks (fun S : Finset J => insert v (S.map e)) c
  refine ⟨C, ?_⟩
  intro x
  rw [eq]
  unfold evaluate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  have missing : v ∉ S.map e := by
    rintro hv
    obtain ⟨j, _, same⟩ := Finset.mem_map.mp hv
    exact absent j same
  rw [Finset.prod_insert missing, Finset.prod_map]
  ring

private def combine (a b : K) (P Q : Finset I → K) (S : Finset I) := a*P S+b*Q S

private theorem evaluate_combine (a b : K) (P Q : Finset I → K) (x : I → K) :
    evaluate (combine a b P Q) x = a*evaluate P x+b*evaluate Q x := by
  classical
  unfold evaluate combine
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem evaluate_sum [Fintype O] (P : O → Finset I → K) (x : I → K) :
    evaluate (fun S => ∑ o, P o S) x = ∑ o, evaluate (P o) x := by
  classical
  unfold evaluate
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

section Field
variable {F : Type*} [Field F] [DecidableEq I] [Fintype O]

/-- Assemble one scalar coefficient table on the original coordinates
from every proper-face model and the two actual height-section models.
The lists can have different lower-dimensional index types. The identity
holds before choosing any particular surviving original mark. -/
theorem assemble_all_oriented_faces {Jf : O → Type*} [∀ o, Fintype (Jf o)]
    (faceAxis : ∀ o, Jf o ↪ I) (face : ∀ o, Finset (Jf o) → F)
    (horizontal : J ↪ I) (v : I) (missing : ∀ j, horizontal j ≠ v)
    (P Q : Finset J → F) (s t : F) :
    ∃ C : Finset I → F, ∀ x : I → F,
      evaluate C x = (∑ o, evaluate (face o) (fun j => x (faceAxis o j))) +
        (t-x v)/(t-s)*evaluate P (fun j => x (horizontal j)) +
        (x v-s)/(t-s)*evaluate Q (fun j => x (horizontal j)) := by
  classical
  choose fc hf using fun o => lift_axes (faceAxis o) (face o)
  obtain ⟨p, hp⟩ := lift_axes horizontal P
  obtain ⟨q, hq⟩ := lift_axes horizontal Q
  obtain ⟨zp, hzp⟩ := lift_times_missing horizontal v missing P
  obtain ⟨zq, hzq⟩ := lift_times_missing horizontal v missing Q
  let w := (t-s)⁻¹
  let flat := combine (t*w) (-s*w) p q
  let height := combine (-w) w zp zq
  refine ⟨combine 1 1 (fun S => ∑ o, fc o S) (combine 1 1 flat height), ?_⟩
  intro x
  simp only [flat, height, evaluate_combine, evaluate_sum, hp, hq, hzp, hzq, hf,
    one_mul, w, div_eq_mul_inv]
  ring

end Field
end OMA.OriginalMultiaffine
