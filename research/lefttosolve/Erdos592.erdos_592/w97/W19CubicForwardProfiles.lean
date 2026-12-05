/- SPDX-License-Identifier: Apache-2.0 -/
import W19ForwardProfiles
import W19TwoPart1
import W19NeighborhoodPruning

/-! A sufficient condition at the first three-summand ordinal. Use the
finite-word order on an alphabet of order type ω^(ω²). The length-n block
has order type ω^(ω²*n), and the entire host has order type ω^(ω³).
The double-length normalization uses the accepted Erdős 591 argument of
@aliuyar1234 (upstream commit 618a8ba165fb9d0097808c5bf546444d1790f289). -/

namespace W97CubicForwardProfiles
open Ordinal Set Erdos591Proof
noncomputable section

abbrev Alphabet := Word (Word ℕ)
abbrev Row (n : ℕ) := Tuple Alphabet n
abbrev Host := Word Alphabet
abbrev target : Ordinal.{0} := (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ (3 : ℕ))

instance : Fact (2 ≤ typeLT Alphabet) := ⟨by
  rw [heightTwoOrderType]
  have h : (1 : Ordinal.{0}) ≤ (ω : Ordinal.{0}) ^ (2 : ℕ) :=
    Order.one_le_iff_pos.mpr (pow_pos omega0_pos _)
  exact (natCast_lt_omega0 2).le.trans
    ((opow_one ω).symm.le.trans (opow_le_opow_right omega0_pos h))⟩

def point (n : ℕ) (x : Row n) : Host := ⟨n,x⟩

theorem host_type : typeLT Host = target := by
  calc typeLT Host = (typeLT Alphabet) ^ (ω : Ordinal) := Word.orderType
       _ = (ω : Ordinal) ^ ((ω ^ (2 : ℕ)) * ω) := by rw [heightTwoOrderType, opow_mul]
       _ = target := by unfold target; rw [pow_succ (ω : Ordinal) 2]

theorem row_type (n : ℕ) :
    typeLT (Row n) = (ω : Ordinal) ^ (ω ^ (2 : ℕ) * (n : Ordinal)) := by
  rw [tupleType, heightTwoOrderType, opow_mul, opow_natCast]

private theorem point_mono (n : ℕ) : StrictMono (point n) :=
  fun _ _ h => (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,h⟩)

private def rowMass (n : ℕ) : W97ForwardProfiles.RowMass (Row n) where
  large S := typeLT {x : Row n // S x} = typeLT (Row n)
  whole := by
    let incl (x : Row n) : {x : Row n // True} := ⟨x,trivial⟩
    exact le_antisymm (type_set_le _) (W19NeighborhoodPruning.monoBound incl (fun _ _ h => h))
  witness S h := by
    have hn : typeLT {x : Row n // S x} ≠ 0 := by
      change typeLT {x : Row n // S x} = typeLT (Row n) at h
      rw [h,row_type]; exact opow_ne_zero _ omega0_ne_zero
    obtain ⟨x⟩ := (type_ne_zero_iff_nonempty (r := LT.lt)).mp hn
    exact ⟨x.val,x.property⟩
  split S h p := by
    classical
    change typeLT {x : Row n // S x} = typeLT (Row n) at h
    let col (x : {x : Row n // S x}) := decide (p x.val)
    obtain ⟨b,hb⟩ := W19PrincipalPartition.vertexPartition
      (ω ^ (2 : ℕ) * (n : Ordinal)) col (h.trans (row_type n)).ge
    cases b with
    | false =>
      right
      let e (x : {x : {z : Row n // S z} // col x = false}) :
          {z : Row n // S z ∧ ¬ p z} :=
        ⟨x.val.val,x.val.property,by simpa [col] using x.property⟩
      exact le_antisymm (type_set_le _)
        ((row_type n).le.trans (hb.trans (W19NeighborhoodPruning.monoBound e (fun _ _ h => h))))
    | true =>
      left
      let e (x : {x : {z : Row n // S z} // col x = true}) :
          {z : Row n // S z ∧ p z} :=
        ⟨x.val.val,x.val.property,by simpa [col] using x.property⟩
      exact le_antisymm (type_set_le _)
        ((row_type n).le.trans (hb.trans (W19NeighborhoodPruning.monoBound e (fun _ _ h => h))))

private theorem independent_blocks (G : SimpleGraph Host) (free : G.CliqueFree 3) (n : ℕ) :
    ∃ d : Row n → Row (n+n), StrictMono d ∧
      ∀ x y, ¬ G.Adj (point (n+n) (d x)) (point (n+n) (d y)) := by
  letI := tupleCountable Alphabet n
  letI := tupleNonempty Alphabet n
  let g := G.comap (point (n+n))
  have hg : g.CliqueFree 3 := by
    intro t ht
    obtain ⟨i,j,k,hij,hik,hjk,_⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact free {point _ i,point _ j,point _ k}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,hik,hjk⟩)
  apply squareIndependent (row_type n) _ g hg
  rw [tupleType,tupleType,pow_add]

/-- Every triangle-free graph whose vertices in each word-length block have
finitely many adjacency profiles toward all later blocks has an independent
set of the full order type. No independence or uniformity inside a block is
assumed, and the finite bound may grow arbitrarily with the block number. -/
theorem independent_of_finite_forward_profiles (G : SimpleGraph Host) (free : G.CliqueFree 3)
    (m : ℕ → ℕ) (c : ∀ i, Row i → Fin (m i))
    (same : ∀ i j, i < j → ∀ x x' : Row i, c i x = c i x' → ∀ y : Row j,
      G.Adj (point i x) (point j y) ↔ G.Adj (point i x') (point j y)) :
    ∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target := by
  classical
  choose d hd ind using independent_blocks G free
  let pt (i : ℕ) (x : Row i) := point (i+i) (d i x)
  let E (i j : ℕ) (x : Row i) (y : Row j) := G.Adj (pt i x) (pt j y)
  have tri : ∀ i j k, i < j → j < k → ∀ x y z, E i j x y → E i k x z → E j k y z → False :=
    fun i j k _ _ x y z xy xz yz => free {pt i x,pt j y,pt k z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)
  obtain ⟨f,hf,B,hB,hcross⟩ := W97ForwardProfiles.full_rows_of_finite_forward_profiles
    Row rowMass E tri (fun i => m (i+i)) (fun i x => c (i+i) (d i x))
    (fun i j h x x' he y => same _ _ (Nat.add_lt_add h h) _ _ he (d j y))
  let S : Set Host := {v | ∃ i, ∃ x : Row (f i), B i x ∧ pt (f i) x = v}
  refine ⟨S, ?_, le_antisymm ((type_set_le S).trans host_type.le) ?_⟩
  · rintro _ ⟨i,x,hx,rfl⟩ _ ⟨j,y,hy,rfl⟩ _ edge
    rcases lt_trichotomy i j with h | rfl | h
    · exact hcross i j h x y hx hy edge
    · exact ind (f i) x y edge
    · exact hcross j i h y x hy hx edge.symm
  · rw [← host_type, Word.orderType]
    have hb : 1 < typeLT Alphabet := one_lt_two.trans_le Fact.out
    apply ((isNormal_opow hb).le_iff_forall_le isSuccLimit_omega0).mpr
    intro t ht
    obtain ⟨n,rfl⟩ := lt_omega0.mp ht
    have st : StrictMono f := fun _ _ h => hf _ _ h
    have hnf : n ≤ f n := st.id_le n
    let e (x : {x : Row (f n) // B n x}) : S := ⟨pt (f n) x.val,n,x.val,x.property,rfl⟩
    have hm : StrictMono e := fun _ _ h => point_mono _ (hd _ h)
    have hmass : typeLT {x : Row (f n) // B n x} = typeLT (Row (f n)) := hB n
    calc (typeLT Alphabet) ^ (n : Ordinal) ≤ (typeLT Alphabet) ^ (f n : Ordinal) :=
           opow_le_opow_right (zero_lt_one.trans hb) (by exact_mod_cast hnf)
         _ = typeLT (Row (f n)) := by rw [opow_natCast,tupleType]
         _ = typeLT {x : Row (f n) // B n x} := hmass.symm
         _ ≤ typeLT S := W19NeighborhoodPruning.monoBound e hm

end
end W97CubicForwardProfiles
