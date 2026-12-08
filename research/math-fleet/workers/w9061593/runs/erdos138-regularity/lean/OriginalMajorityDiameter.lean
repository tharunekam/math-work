import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace E138Regularity.Higher.Majority
open Finset

/-- A strict majority represents each cyclic field or ring element by a
difference of two actually occupied residues; primality is unnecessary. -/
theorem residue_difference_of_majority {m : ℕ} [NeZero m] (D : Finset (ZMod m))
    (large : m<2*D.card) (t : ZMod m) : ∃ a∈D, ∃ b∈D, t=a-b := by
  classical
  let H := D.map (Equiv.addRight t).toEmbedding
  have same : H.card=D.card := Finset.card_map _
  have count := Finset.card_union_add_card_inter D H
  have cap := Finset.card_le_univ (D∪H)
  rw [ZMod.card] at cap
  have nonempty : 0<(D∩H).card := by omega
  obtain ⟨a,h⟩ := Finset.card_pos.mp nonempty
  obtain ⟨ha,hh⟩ := Finset.mem_inter.mp h
  obtain ⟨b,hb,eq⟩ := Finset.mem_map.mp hh
  change b+t=a at eq
  exact ⟨a,ha,b,hb,by rw [←eq]; abel⟩

/-- In an original integer row with both diameter endpoints marked, a
majority after identifying those endpoints fills its entire diameter by
two positive and two negative actual row elements. The output equality is
ordinary, before transport along any physical arithmetic progression. -/
theorem majority_diameter_four_difference {m : ℕ} (pos : 0<m) (R : Finset ℕ)
    (zero : 0∈R) (top : m∈R) (cap : ∀ a∈R, a≤m) (large : m<2*(R.card-1))
    (t : ℕ) (bound : t≤m) :
    ∃ a∈R, ∃ b∈R, ∃ c∈R, ∃ d∈R, t+c+d=a+b := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  by_cases atTop : t=m
  · exact ⟨m,top,0,zero,0,zero,0,zero,by omega⟩
  have tlt : t<m := by omega
  let R₀ := R.erase m
  let D := R₀.image (fun a : ℕ => (a : ZMod m))
  have strict {a : ℕ} (ha : a∈R₀) : a<m := by
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    have := cap a mem
    omega
  have inject : Set.InjOn (fun a : ℕ => (a : ZMod m)) (R₀ : Set ℕ) := by
    intro a ha b hb eq
    have vals := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (strict ha),Nat.mod_eq_of_lt (strict hb)] using vals
  have size : D.card=R.card-1 := by
    dsimp only [D]
    rw [Finset.card_image_of_injOn inject]
    exact Finset.card_erase_of_mem top
  obtain ⟨a,ha,b,hb,eq⟩ := residue_difference_of_majority D (size.symm ▸ large) (t:ZMod m)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have ordinary : (t+j)%m=i := by
    have field : ((t+j : ℕ):ZMod m)=(i:ZMod m) := by
      push_cast
      exact eq_sub_iff_add_eq.mp eq
    have vals := congrArg ZMod.val field
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (strict hi)] using vals
  have im : i∈R := (mem_erase.mp hi).2
  have jm : j∈R := (mem_erase.mp hj).2
  by_cases first : t+j<m
  · rw [Nat.mod_eq_of_lt first] at ordinary
    exact ⟨i,im,0,zero,j,jm,0,zero,by omega⟩
  · have lower : m≤t+j := by omega
    have jlt := strict hj
    have upper : t+j-m<m := by omega
    rw [Nat.mod_eq_sub_mod lower,Nat.mod_eq_of_lt upper] at ordinary
    exact ⟨i,im,m,top,j,jm,0,zero,by omega⟩

end E138Regularity.Higher.Majority
