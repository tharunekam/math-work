import lemmas.PrimitiveDepthAssembly
import lemmas.PrimitiveFiniteChannelRows

namespace PrimitiveSelector

private theorem period_large (j : Nat) : selectorPeriod (j+3) = 6250*25^j := by
  unfold selectorPeriod
  rw [show 2*(j+3)-1=5+2*j by omega, Nat.pow_add, Nat.pow_mul]
  change 2*(3125*25^j)=6250*25^j
  omega

/-- At every positive depth the selected first root 1 can fail for every
choice of the other coordinates, on an input that does have a restricted
representation with roots 3 and 1. -/
theorem represented_failure_every_depth (k : Nat) (hk : 0 < k) :
    ∃ n x y : Nat, FailedSelectorAt k n x y := by
  by_cases small : k ≤ 2
  · exact first_two_depths k hk small
  obtain ⟨j, hj⟩ : ∃ j, k=j+3 := ⟨k-3, by omega⟩
  subst k
  have ep := period_large j
  have positive : 0 < 25^j := Nat.pow_pos (by decide)
  have enough : 6250 ≤ selectorPeriod (j+3) := by omega
  have budget : 100*(j+3+1) ≤ selectorPeriod (j+3) := by
    rw [ep]
    exact large_depth_budget j
  obtain ⟨t,u,seven,thirtyOne,bound⟩ :=
    two_channel_cutoffs (j+3) (selectorPeriod (j+3)) enough budget
  obtain ⟨x,y,hx,hxx,hy,h8,h9,h5,rows₀,rows₁⟩ :=
    finite_channel_coordinates (j+3) (t+1) (u+1) (3^selectorPeriod (j+3)) hk
  refine ⟨10+x^2+y^2,x,y,failure_of_crt_coordinates (by omega) bound hx hxx hy h8 h9 h5 ?_ ?_ rows₀ rows₁⟩
  · exact Nat.le_of_lt seven.length
  · have ht := thirtyOne.length
    omega

/-- The inputs at distinct positive depths are different, since their exact
5-adic orders are different. -/
theorem failure_depth_unique {k l n x y u v : Nat}
    (a : FailedSelectorAt k n x y) (b : FailedSelectorAt l n u v) : k=l := by
  have hk := exact_five_order a.2.2.2.1
  have hl := exact_five_order b.2.2.2.1
  by_cases lt : k<l
  · exact False.elim (hk.2 (Nat.dvd_trans (Nat.pow_dvd_pow 5 (by omega)) hl.1))
  by_cases gt : l<k
  · exact False.elim (hl.2 (Nat.dvd_trans (Nat.pow_dvd_pow 5 (by omega)) hk.1))
  omega

#print axioms represented_failure_every_depth
#print axioms failure_depth_unique
end PrimitiveSelector
