import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Ordinary starting indices of different equal length grid blocks cannot
overlap; after restriction to fewer than p indices a cyclic prime orbit is injective. -/
theorem short_grid_index_unique (K i j n m : ℕ) (hn : n<K) (hm : m<K)
    (same : i*K+n=j*K+m) : i=j ∧ n=m := by
  have earlier (a b t u : ℕ) (lt : a<b) (ht : t<K) : a*K+t < b*K+u := by
    calc
      a*K+t < a*K+K := Nat.add_lt_add_left ht _
      _ = (a+1)*K := (Nat.succ_mul _ _).symm
      _ ≤ b*K := Nat.mul_le_mul_right _ lt
      _ ≤ b*K+u := Nat.le_add_right _ _
  have h : i=j := by
    rcases lt_trichotomy i j with small | identical | big
    · exact False.elim ((ne_of_lt (earlier i j n m small hn)) same)
    · exact identical
    · exact False.elim ((ne_of_lt (earlier j i m n big hm)) same.symm)
  subst j
  exact ⟨rfl,Nat.add_left_cancel same⟩

theorem true_grid_half_cover {p K:ℕ} (length:0<K) (fit:K≤p) : p≤2*(K*(p/K)) := by
  have quotient : 1≤p/K := by exact (Nat.le_div_iff_mul_le length).mpr (by simpa using fit)
  have remainder:=Nat.mod_lt p length
  have euclid:=Nat.mod_add_div p K
  have kl:K≤K*(p/K):=by simpa using Nat.mul_le_mul_left K quotient
  omega

theorem original_grid_index_injective {p K:ℕ} [Fact p.Prime] (a q:ZMod p) (nonzero:q≠0) :
    Function.Injective (fun (z:Fin (p/K)×Fin K)=>
      a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change a+q*((i.val*K+u.val:ℕ):ZMod p)=a+q*((j.val*K+v.val:ℕ):ZMod p) at he
  have cancel:=mul_left_cancel₀ nonzero (add_left_cancel he)
  have below (j:Fin (p/K)) (v:Fin K) : j.val*K+v.val<p := by
    calc
      _ < (j.val+1)*K := by rw [Nat.succ_mul];exact Nat.add_lt_add_left v.isLt _
      _ ≤ (p/K)*K := Nat.mul_le_mul_right K j.isLt
      _ ≤ _ := Nat.div_mul_le_self p K
  have indices:=congrArg ZMod.val cancel
  rw [ZMod.val_natCast_of_lt (below i u),ZMod.val_natCast_of_lt (below j v)] at indices
  obtain ⟨sameJ,sameU⟩:=short_grid_index_unique K i.val j.val u.val v.val u.isLt v.isLt indices
  exact Prod.ext (Fin.ext sameJ) (Fin.ext sameU)

end E138Regularity.Higher
