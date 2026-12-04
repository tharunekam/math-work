/- SPDX-License-Identifier: Apache-2.0
A shared physical binary cube supports two independently prescribed families
of split levels at the first limit. Last leaves of nonfinal runs are defined
by their position among the actual natural labels of the two streams.
-/
import W19OmegaLadder
import Mathlib.Data.Nat.Bitwise
namespace W19OmegaRootCuts
open Set
noncomputable section

def Mark (J : Set ℕ) (i : ℕ) := i=0 ∨ ∃ q∈J, i=2^q

def size (n : ℕ) := 2^(n+2)

def X (f : ℕ → ℕ) (n : ℕ) : Set ℕ := {a | ∃ i<size n, a=f (3*i)}
def Y (f : ℕ → ℕ) (J : Set ℕ) (offset : ℕ) : Set ℕ :=
  {a | ∃ i, Mark J i ∧ a=f (3*i+offset)}

/-- The next opponent point occurs before every later owner point and at
least one owner point lies beyond it. This is precisely a nonfinal run end. -/
def Cut (A B : Set ℕ) (a : ℕ) := a∈A ∧ ∃ b∈B, a<b ∧
  (∀ z∈A, a<z → b<z) ∧ ∃ z∈A, b<z

theorem mark_room {J : Set ℕ} {q i : ℕ} (bound : ∀ r∈J,r<q) (h : Mark J i) :
    i+1<size q := by
  have hp : 0<2^q := Nat.two_pow_pos q
  change i+1<2^(q+2)
  rcases h with rfl|⟨r,hr,rfl⟩
  · rw [pow_succ,pow_succ]
    omega
  · have hle : 2^r≤2^q := Nat.pow_le_pow_right (by decide) (bound r hr).le
    rw [pow_succ,pow_succ]
    omega

theorem cut_iff {f : ℕ → ℕ} (hf : StrictMono f) {n : ℕ} {J : Set ℕ}
    (bound : ∀ r∈J,r<n) {d : ℕ} (hlo : 0<d) (hhi : d<3) (i : ℕ) :
    Cut (X f n) (Y f J d) (f (3*i)) ↔ Mark J i := by
  constructor
  · rintro ⟨_,_,⟨j,hj,rfl⟩,hij,hnext,_⟩
    have hle : i≤j := by have h := hf.lt_iff_lt.mp hij; omega
    have eq : i=j := by
      by_contra! hn
      have hij' : i<j := lt_of_le_of_ne hle hn
      have hz := hnext (f (3*j)) ⟨j,by have h := mark_room bound hj; omega,rfl⟩
        (hf (by omega))
      have bad := hf.lt_iff_lt.mp hz
      omega
    exact eq ▸ hj
  · intro hi
    have room := mark_room bound hi
    refine ⟨⟨i,by omega,rfl⟩,f (3*i+d),⟨i,hi,rfl⟩,hf (by omega),?_,
      f (3*(i+1)),⟨i+1,room,rfl⟩,hf (by omega)⟩
    rintro _ ⟨j,_,rfl⟩ h
    have h' := hf.lt_iff_lt.mp h
    exact hf (by omega)

theorem disjoint_streams {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) (J K : Set ℕ) :
    Disjoint (X f n) (Y f J 1) ∧ Disjoint (X f n) (Y f K 2) ∧
      Disjoint (Y f J 1) (Y f K 2) := by
  refine ⟨Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  all_goals
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,eq⟩
    have := hf.injective eq
    omega

/-- A node at bit level q in the complete binary tree has a single prefix
above q; its two children have opposite values at q. Numeric bit 0 is the
split one level above terminals. -/
def Split (used : ℕ → Prop) (q : ℕ) := ∃ i j, used i ∧ used j ∧
  (∀ k, q<k → i.testBit k=j.testBit k) ∧ i.testBit q≠j.testBit q

theorem split_mark_iff (J : Set ℕ) (q : ℕ) : Split (Mark J) q ↔ q∈J := by
  constructor
  · rintro ⟨i,j,hi,hj,_,hne⟩
    by_contra hq
    have absent (a : ℕ) (ha : Mark J a) : a.testBit q=false := by
      rcases ha with rfl|⟨r,hr,rfl⟩
      · exact Nat.zero_testBit _
      · exact Nat.testBit_two_pow_of_ne (fun eq => hq (eq ▸ hr))
    exact hne ((absent i hi).trans (absent j hj).symm)
  · intro hq
    refine ⟨0,2^q,Or.inl rfl,Or.inr ⟨q,hq,rfl⟩,?_,?_⟩
    · intro k hk
      rw [Nat.zero_testBit,Nat.testBit_two_pow_of_ne hk.ne]
    · rw [Nat.zero_testBit,Nat.testBit_two_pow_self]
      decide

theorem split_cut_iff {f : ℕ → ℕ} (hf : StrictMono f) {n d : ℕ} {J : Set ℕ}
    (bound : ∀ r∈J,r<n) (hlo : 0<d) (hhi : d<3) (q : ℕ) :
    Split (fun i => Cut (X f n) (Y f J d) (f (3*i))) q ↔ q∈J := by
  have eq : (fun i => Cut (X f n) (Y f J d) (f (3*i))) = Mark J :=
    funext (fun i => propext (cut_iff hf bound hlo hhi i))
  rw [eq,split_mark_iff]

/-- On a single chronological triple, both of the prescribed local splitting
profiles of X are exact. No condition on the B–C game is imposed here. -/
theorem two_profiles {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) (J K : Set ℕ)
    (hj : ∀ r∈J,r<n) (hk : ∀ r∈K,r<n) :
    Disjoint (X f n) (Y f J 1) ∧ Disjoint (X f n) (Y f K 2) ∧
      Disjoint (Y f J 1) (Y f K 2) ∧
      (∀ i, Cut (X f n) (Y f J 1) (f (3*i)) ↔ Mark J i) ∧
      (∀ i, Cut (X f n) (Y f K 2) (f (3*i)) ↔ Mark K i) ∧
      (∀ q, Split (fun i => Cut (X f n) (Y f J 1) (f (3*i))) q ↔ q∈J) ∧
      ∀ q, Split (fun i => Cut (X f n) (Y f K 2) (f (3*i))) q ↔ q∈K := by
  obtain ⟨a,b,c⟩ := disjoint_streams hf n J K
  exact ⟨a,b,c,cut_iff hf hj (by decide) (by decide),cut_iff hf hk (by decide) (by decide),
    split_cut_iff hf hj (by decide) (by decide),split_cut_iff hf hk (by decide) (by decide)⟩

end
end W19OmegaRootCuts
