import CommonAffineFrequencyLines

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

private theorem sum_shift_multiset {G : Type*} [AddCommMonoid G] (b : G) (s : Multiset G) :
    (s.map (fun x => b+x)).sum = s.card • b + s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, add_nsmul, Nat.succ_eq_add_one, add_assoc, add_left_comm, add_comm]

private theorem translated_freiman_input {G : Type*} [AddCommMonoid G] (m : ℕ)
    (C A : Set G) (b : G) (hb : ∀ x∈C, b+x∈A) :
    IsAddFreimanHom m C A (fun x => b+x) where
  mapsTo := fun _ hx => hb _ hx
  map_sum_eq_map_sum s t _ _ hs ht sum := by
    rw [sum_shift_multiset, sum_shift_multiset, hs, ht, sum]

/-- Merge different orientations and translated coordinate domains into one vector of
Freiman maps, so a single spectrum produces the actual shared progression. -/
theorem simultaneous_shifted_freiman_slices {p : ℕ} [Fact p.Prime] {I : Type*}
    (A : I → Finset (ZMod p)) (b : I → ZMod p) (φ : I → ZMod p → ZMod p)
    (law : ∀ i, IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (φ i))
    (C : Finset (ZMod p)) (nonempty : C.Nonempty)
    (hit : ∀ i x, x∈C → b i+x∈A i) (r : ℕ) (rp : 1≤r) (mass : 1≤density C*(4:ℝ)^r) :
    ∃ Λ : Finset (AddChar (ZMod p) ℂ),
      Λ.card ≤ ⌈128*(Real.log 2+((4096*r^2*(r+2)^2:ℕ):ℝ)*Real.log (1/density C))⌉₊ ∧
      ∀ m L : ℕ, 0<m → L≤p → (m+1)^(2*Λ.card)<p →
        2*(L:ℝ)*(4/(m:ℝ)) ≤ density C/(8*max 1 (Λ.card:ℝ)) →
        ∃ (q a : ZMod p) (slope intercept : I → ZMod p), q≠0 ∧
          (shortMultiples q L).card=L ∧
          L*C.card ≤ p*((range L).filter (fun j => a+j • q ∈ C)).card ∧
          ∀ j<L, a+j • q∈C → ∀ i, φ i (b i+(a+j • q))=intercept i+j • slope i := by
  classical
  let F (i:I) (x:ZMod p) := φ i (b i+x)
  have laws (i:I) : IsAddFreimanHom 6 (C : Set (ZMod p)) Set.univ (F i) :=
    (law i).comp (translated_freiman_input 6 C (A i) (b i) (hit i))
  obtain ⟨Λ,rank,slice⟩ := freiman_dyadic_affine_slice C nonempty
    (fun x i => F i x) (freiman_coordinate_vector F laws) r rp mass
  refine ⟨Λ,rank,?_⟩
  intro m L hm hp size scale
  obtain ⟨q,a,slope,intercept,nz,len,amount,aff⟩ := slice m L hm hp size scale
  refine ⟨q,a,slope,intercept,nz,len,amount,?_⟩
  intro j hj hC i
  exact congrFun (aff j hj hC) i

end E138Regularity.Higher
