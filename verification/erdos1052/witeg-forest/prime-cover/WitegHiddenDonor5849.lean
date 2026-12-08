prelude
import WitegTerminalLevel5849
import WitegCatalogPartition

namespace WitegHiddenDonor5849
open WitegForest WitegGenuineDispatch WitegCatalogPartition WitegTerminalLevel5849

/-- Every actual donor charged to the omitted mass has an actual successor
in one of the three geometric strips, at the improved dyadic lower cutoff. -/
theorem exponents {c : Config} {z m d L p : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (base : c.w=5849) (strict : d<m) (live : Live c z m d stripped s ps)
    (effective : L=WitegRow5849.effective s) (mem : p∈omitted stripped ps L) :
    ∃ k i j : Nat, 1≤k ∧ p+1=2^k*5849^i*z^j ∧ outside 100 5 k i j := by
  obtain ⟨hm,miss⟩ := List.mem_filter.mp mem
  obtain ⟨hp,strip⟩ := List.mem_filter.mp hm
  have terminal : stripped p=1 := of_decide_eq_true strip
  have notListed : p∉possible L := by simpa using miss
  have floor : WitegRow5849.effective s ≤ p := WitegBalanceJump.covers live.balance strict (by decide)
    (fun q hq => (live.ground q hq).1) p hp
  have lp : L≤p := effective ▸ floor
  have off : p∉row.terminals := fun listed => notListed (List.mem_filter.mpr ⟨listed,decide_eq_true lp⟩)
  obtain ⟨_,permitted,k,i,j,hk,_,form⟩ := live.ground p hp
  have tests := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp permitted).1).1
  have early : 2100≤p ∧ p≠c.w := of_decide_eq_true tests
  have ordinary : p≠5849 := base ▸ early.2
  have representation : p+1=2^k*5849^i*z^j := by
    simpa only [base,terminal,Nat.mul_one,Nat.mul_assoc] using form
  refine ⟨k,i,j,hk,representation,?_⟩
  exact (WitegCatalogPartition.split5849 hk representation early.1 ordinary
    (live.resources p (List.mem_append_right _ hp)).2).resolve_left off

theorem distinct {c : Config} {z m d L : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (live : Live c z m d stripped s ps) : (omitted stripped ps L).Nodup :=
  ((live.pool.sublist (List.sublist_append_right s.tags ps)).sublist List.filter_sublist).sublist List.filter_sublist

#print axioms exponents
#print axioms distinct
end WitegHiddenDonor5849
