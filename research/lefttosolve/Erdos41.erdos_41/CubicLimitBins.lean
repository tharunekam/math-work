module

prelude
public import CubicLimitPacking
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card

@[expose] public section
namespace Erdos41.CubicLimitBins
open CubicLimitPacking

noncomputable def prefix (A : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (·∈A)

theorem member_prefix {A : Set ℕ} {N x : ℕ} :
    x∈prefix A N ↔ x∈A ∧ 1≤x ∧ x≤N := by
  classical
  simp [prefix,and_assoc,and_left_comm,and_comm]

theorem card_prefix (A : Set ℕ) (N : ℕ) :
    (prefix A N).card=(A∩Set.Icc 1 N).ncard := by
  have eq : (↑(prefix A N) : Set ℕ)=A∩Set.Icc 1 N := by
    ext x
    exact member_prefix
  rw [←eq,Set.ncard_coe_finset]

noncomputable def block (A : Set ℕ) (l r : ℕ) := prefix A r \ prefix A l

theorem member_block {A : Set ℕ} {l r x : ℕ} :
    x∈block A l r ↔ x∈A ∧ l<x ∧ x≤r := by
  classical
  simp only [block,Finset.mem_sdiff,member_prefix]
  constructor
  · rintro ⟨⟨hx,px,rx⟩,lo⟩
    refine ⟨hx,?_,rx⟩
    by_contra h
    exact lo ⟨hx,px,by omega⟩
  · rintro ⟨hx,lx,rx⟩
    exact ⟨⟨hx,by omega,rx⟩,fun h => by obtain ⟨_,_,e⟩ := h; omega⟩

theorem card_block (A : Set ℕ) (l r : ℕ) (hr : l≤r) :
    (block A l r).card=(prefix A r).card-(prefix A l).card := by
  apply Finset.card_sdiff_of_subset
  intro x hx
  obtain ⟨h,p,q⟩ := member_prefix.mp hx
  exact member_prefix.mpr ⟨h,p,Nat.le_trans q hr⟩

theorem block_mono (A : Set ℕ) (l x y r : ℕ) (a : l≤x) (b : y≤r) :
    block A x y⊆block A l r := by
  intro t ht
  obtain ⟨e,one,two⟩ := member_block.mp ht
  exact member_block.mpr ⟨e,by omega,by omega⟩

private noncomputable def sample (s : Finset ℕ) (u : ℕ) : ℕ :=
  if h : u<s.card then ((Fintype.equivFin (↥s)).symm ⟨u,by simpa using h⟩).val else 0

private theorem sample_mem (s : Finset ℕ) (u : ℕ) (h : u<s.card) : sample s u∈s := by
  rw [sample,dif_pos h]
  exact Subtype.property _

private theorem sample_injective (s : Finset ℕ) (u w : ℕ) (hu : u<s.card) (hw : w<s.card)
    (e : sample s u=sample s w) : u=w := by
  simp only [sample,dif_pos hu,dif_pos hw] at e
  have h := (Fintype.equivFin (↥s)).symm.injective (Subtype.ext e)
  exact congrArg Fin.val h

theorem capacity_of_counts (A : Set ℕ) (B3 : NtupleCondition A 3) (L v H : ℕ)
    (counts : ∀k<L,∀b,8^k≤b → b<5*8^k →
      amount L v k≤(block A (b*H) ((b+1)*H)).card) :
    L*(v^3*64^L)≤4*H+1 := by
  let sites (_k b u : ℕ) := sample (block A (b*H) ((b+1)*H)) u
  apply CubicLimitPacking.capacity B3 L v H sites
  · intro k hk b lo hi u inside
    have hit := sample_mem (block A (b*H) ((b+1)*H)) u (Nat.lt_of_lt_of_le inside (counts k hk b lo hi))
    exact member_block.mp hit
  · intro k hk b lo hi u hu w hw eq
    have n := counts k hk b lo hi
    exact sample_injective _ u w (Nat.lt_of_lt_of_le hu n) (Nat.lt_of_lt_of_le hw n) eq

end Erdos41.CubicLimitBins
#print axioms Erdos41.CubicLimitBins.card_prefix
#print axioms Erdos41.CubicLimitBins.capacity_of_counts
