/- SPDX-License-Identifier: Apache-2.0 -/
import W19AdaptiveCuts
import Mathlib.Data.Nat.Pairing

namespace W97AdaptiveCubic
open Ordinal Set Erdos591Proof W97CubicForwardProfiles W97AdaptiveCuts
noncomputable section

private abbrev rank (n : ℕ) : Ordinal.{0} := typeLT (Row n)

private theorem rank_eq (n : ℕ) : rank n = (typeLT Alphabet) ^ (n : Ordinal) :=
  (tupleType Alphabet n).trans (opow_natCast (typeLT Alphabet) n).symm

private theorem target_eq : target = (typeLT Alphabet) ^ (ω : Ordinal) :=
  host_type.symm.trans (Word.orderType (X := Alphabet))

private theorem rank_mono {n m : ℕ} (h : n ≤ m) : rank n ≤ rank m := by
  rw [rank_eq n, rank_eq m]
  exact opow_le_opow_right (zero_lt_one.trans (one_lt_two.trans_le Fact.out)) (Nat.cast_le.mpr h)

private theorem rank_above {θ : Ordinal.{0}} (h : θ < target) : ∃ n, θ < rank n := by
  have hp : 0 < typeLT Alphabet := zero_lt_one.trans (one_lt_two.trans_le Fact.out)
  obtain ⟨t,ht,high⟩ := (lt_opow_of_isSuccLimit hp.ne' isSuccLimit_omega0).mp (h.trans_eq target_eq)
  obtain ⟨n,rfl⟩ := lt_omega0.mp ht
  exact ⟨n,high.trans_eq (rank_eq n).symm⟩

private theorem room_for_cells (b k : ℕ) : typeLT (Row k ×ₗ Row b) = rank (b+k) := by
  calc typeLT (Row k ×ₗ Row b) = rank b * rank k := lexProductType (X := Row k) (Y := Row b)
       _ = (typeLT Alphabet)^b * (typeLT Alphabet)^k :=
         congrArg₂ (· * ·) (tupleType Alphabet b) (tupleType Alphabet k)
       _ = (typeLT Alphabet)^(b+k) := (pow_add _ b k).symm
       _ = rank (b+k) := (tupleType Alphabet (b+k)).symm

private theorem codes (m : ℕ) : ∃ c : ℕ → Row m, Function.Surjective c := by
  let := tupleCountable Alphabet m
  let := tupleNonempty Alphabet m
  exact exists_surjective_nat (Row m)

/-- Recover the full order type from a scheduled representative in every
cell of each opened row. Cell codes can have any enumeration order. -/
private theorem normalized (G : SimpleGraph Host) (A : ℕ → Set Host) (b k : ℕ → ℕ)
    (bgrow : ∀ j, j ≤ b j) (kgrow : ∀ j, j ≤ k j)
    (room : ∀ j, rank (b j + k j) ≤ typeLT (A j))
    (ambient : ∀ x : Source A, ∃ m, typeLT (G.neighborSet x.val) < rank m)
    (within : ∀ i, G.IsIndepSet (A i))
    (small : ∀ i j, i ≠ j → typeLT (highCenters G A b i j) < rank (b i)) :
    ∃ S : Set Host, S ⊆ (⋃ j, A j) ∧ G.IsIndepSet S ∧ typeLT S = target := by
  classical
  choose d hd using fun j : ℕ => Erdos591Proof.fit (X := Row (k j) ×ₗ Row (b j)) (Y := A j)
    ((room_for_cells (b j) (k j)).le.trans (room j))
  choose code covers using fun j : ℕ => codes (k j)
  let a : A 0 := d 0 (toLex (code 0 0, Classical.choice (tupleNonempty Alphabet (b 0))))
  let : Nonempty (Source A) := ⟨⟨a.val,Set.mem_iUnion.mpr ⟨0,a.property⟩⟩⟩
  have rule := W97AdaptiveCuts.rules G A b k d hd code bgrow ambient within small
  let slot (n : ℕ) := (Nat.unpair n).1
  let cell (n : ℕ) := (Nat.unpair n).2
  have fair (i c : ℕ) : ∃ n, slot n = i ∧ cell n = c := by
    exact ⟨Nat.pair i c,by simp [slot],by simp [cell]⟩
  obtain ⟨r,p,inc,_,visits,noEdge,_⟩ :=
    W97AdaptiveRows.independent_selection rule slot cell Nat.unpair_left_le fair
  let S : Set Host := range (fun n : ℕ => (p n).val)
  have ordered : StrictMono r := fun _ _ h => inc _ _ h
  have mass (i : ℕ) : rank (k (r i)) ≤ typeLT S := by
    have has (u : Row (k (r i))) :
        ∃ t : Row (b (r i)), (d (r i) (toLex (u,t))).val ∈ S := by
      obtain ⟨c,hc⟩ := covers (r i) u
      obtain ⟨n,_,t,ht⟩ := visits i c
      exact ⟨t,n,by simpa only [hc] using ht⟩
    choose t ht using has
    let e (u : Row (k (r i))) : S := ⟨(d (r i) (toLex (u,t u))).val,ht u⟩
    have he : StrictMono e := fun _ _ h => hd (r i) (Prod.Lex.lt_iff.mpr (Or.inl h))
    exact W19NeighborhoodPruning.monoBound e he
  refine ⟨S,?_,?_,le_antisymm ((type_set_le S).trans host_type.le) ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (p n).property
  · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ _ edge
    rcases lt_trichotomy n m with h | rfl | h
    · exact noEdge n m h edge
    · exact edge.ne rfl
    · exact noEdge m n h edge.symm
  · rw [target_eq]
    have base : 1 < typeLT Alphabet := one_lt_two.trans_le Fact.out
    apply ((isNormal_opow base).le_iff_forall_le isSuccLimit_omega0).mpr
    intro t ht
    obtain ⟨n,rfl⟩ := lt_omega0.mp ht
    exact (rank_eq n).ge.trans ((rank_mono ((ordered.id_le n).trans (kgrow (r n)))).trans (mass n))

/-- Jointly unbounded reserve and output exponents suffice. For each ordered
pair the allowed exception is an entire smaller-rank set of source vertices
whose neighborhood section reaches the destination reserve. -/
theorem independent_of_small_high_centers (G : SimpleGraph Host) (A : ℕ → Set Host)
    (b k : ℕ → ℕ) (cofinal : ∀ p q L : ℕ, ∃ j, L < j ∧ p ≤ b j ∧ q ≤ k j)
    (room : ∀ j, typeLT (Row (b j + k j)) ≤ typeLT (A j))
    (ambient : ∀ x ∈ (⋃ j, A j), typeLT (G.neighborSet x) < target)
    (within : ∀ i, G.IsIndepSet (A i))
    (small : ∀ i j, i ≠ j → typeLT (highCenters G A b i j) < typeLT (Row (b i))) :
    ∃ S : Set Host, S ⊆ (⋃ j, A j) ∧ G.IsIndepSet S ∧ typeLT S = target := by
  classical
  choose step later largeB largeK using fun n L : ℕ => cofinal n n L
  let f : ℕ → ℕ := Nat.rec (step 0 0) (fun n prev => step (n+1) prev)
  have inc : StrictMono f := strictMono_nat_of_lt_succ (fun n => later (n+1) (f n))
  have grow (n : ℕ) : n ≤ b (f n) ∧ n ≤ k (f n) := by
    cases n with
    | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    | succ n => exact ⟨largeB (n+1) (f n),largeK (n+1) (f n)⟩
  let C (n : ℕ) := A (f n)
  have sub : (⋃ n, C n) ⊆ (⋃ j, A j) := by
    intro x hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨f n,hn⟩
  obtain ⟨S,hS,ind,full⟩ := normalized G C (fun n => b (f n)) (fun n => k (f n))
    (fun n => (grow n).1) (fun n => (grow n).2) (fun n => room (f n))
    (fun x => rank_above (ambient x.val (sub x.property))) (fun n => within (f n))
    (fun i j hij => small (f i) (f j) (fun h => hij (inc.injective h)))
  exact ⟨S,hS.trans sub,ind,full⟩

/-- In a triangle-free graph a full neighborhood already supplies the desired
independent set, so the ambient-neighborhood hypothesis can be discharged. -/
theorem triangle_free_independent_of_small_high_centers (G : SimpleGraph Host) (free : G.CliqueFree 3)
    (A : ℕ → Set Host) (b k : ℕ → ℕ)
    (cofinal : ∀ p q L : ℕ, ∃ j, L < j ∧ p ≤ b j ∧ q ≤ k j)
    (room : ∀ j, typeLT (Row (b j + k j)) ≤ typeLT (A j))
    (within : ∀ i, G.IsIndepSet (A i))
    (small : ∀ i j, i ≠ j → typeLT (highCenters G A b i j) < typeLT (Row (b i))) :
    ∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target := by
  classical
  by_cases h : ∀ x ∈ (⋃ j, A j), typeLT (G.neighborSet x) < target
  · obtain ⟨S,_,ind,full⟩ := independent_of_small_high_centers G A b k cofinal room h within small
    exact ⟨S,ind,full⟩
  · push Not at h
    obtain ⟨x,_,big⟩ := h
    exact ⟨G.neighborSet x,G.isIndepSet_neighborSet_of_triangleFree free x,
      le_antisymm ((type_set_le _).trans host_type.le) big⟩

end
end W97AdaptiveCubic
