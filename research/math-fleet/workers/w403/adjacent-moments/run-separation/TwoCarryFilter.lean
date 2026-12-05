import SeparatedTheorem

namespace AdjacentMoments.RunMasks
open LeadingMoment

theorem extra_sum {P S : List Nat} (sub : P.Sublist S) (nodup : S.Nodup) (k : Nat)
    (outside : ∀ i∈S,i∉P → k≤i) :
    P.sum+k*(S.length-P.length)≤S.sum := by
  induction sub with
  | slnil => simp
  | @cons p s x sub ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nodup
    have hxp : x∉p := fun hp => hx (sub.subset hp)
    have hk := outside x (by simp) hxp
    have h := ih hn (fun i hi hin => outside i (by simp [hi]) hin)
    have hl := sub.length_le
    have he : s.length+1-p.length=s.length-p.length+1 := by omega
    simp only [List.length_cons,List.sum_cons,he,Nat.mul_add,Nat.mul_one]
    omega
  | @cons_cons p s x sub ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nodup
    have h := ih hn (fun i hi hin => outside i (by simp [hi]) (by
      intro hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hx hi
      · exact hin hp))
    simp only [List.sum_cons,List.length_cons,Nat.succ_sub_succ_eq_sub]
    omega

theorem small_product (S T : List Nat) (h4 : ∀ x∈S,4≤x) (hm : 5≤T.length)
    (hc : S.length≤T.length) (hp : S.prod≤T.prod) : moment 1 S < moment 3 T := by
  have upper := (twoSided 1 4 (by decide) (by decide) S h4).2
  have lower : rising 3 T.length*T.prod ≤ moment 3 T := by
    rw [moment_eq]
    have cap (f : Nat→Nat) (n : Nat) : f n≤prefixSum f n := by
      cases n with
      | zero => exact .refl
      | succ n => exact Nat.le_add_left _ _
    simpa [term,top] using cap (term 3 T) T.length
  have hnum : 8≤3*(T.length+1)*(T.length+2) := by grind
  have hfrac : 4*rising 1 T.length ≤ 3*rising 3 T.length := by
    have a := Nat.mul_le_mul_right (rising 1 T.length) hnum
    have b := RunLeading.rising3 T.length
    grind
  have c := Nat.mul_le_mul (RunLeading.factorial_le hc) hp
  have d := Nat.mul_le_mul_right T.prod hfrac
  have e := Nat.mul_le_mul_left 4 c
  have f := Nat.mul_le_mul_left 3 lower
  simp only [Nat.mul_assoc] at d
  omega

/-- If the forced prefix is short by at most two weights, a product/size test decides
the remaining parity-compatible alternatives, even with no bound on ordinary indices. -/
theorem up_to_two_missing (S T P : List Nat) (R : Nat)
    (hs : S.Pairwise (· < ·)) (ht : T.Pairwise (· < ·)) (hp : P.Pairwise (· < ·))
    (hr2 : 2≤R) (hr : ∀ j∈T,R≤j) (hm : 5≤T.length) (he : S.length%2=T.length%2)
    (hpm : mask P=3*mask T) (hw : ∀ j∈P,j<2*R+2)
    (hshort : P.length≤T.length ∧ T.length≤P.length+2)
    (small : P.sum≤T.sum)
    (large : T.sum+T.length≤P.sum+(2*R+2)*(T.length-P.length)) :
    moment 1 (weights S) ≠ moment 3 (weights T) := by
  intro eq
  have hS := ordinary_in_range S T R hs hr eq
  obtain ⟨a,ha⟩ := precision 1 R S ⟨1,rfl⟩ hs hS
  obtain ⟨b,hb⟩ := precision 3 R T ⟨2,rfl⟩ ht hr
  have e : mask P+2^(2*R+2)*b=mask S+2^(2*R+2)*a := by omega
  have hmod := congrArg (fun n => n%2^(2*R+2)) e
  simp only [Nat.add_mul_mod_self_left] at hmod
  have members := prefix_subset P S hp hs (2*R+2) hmod hw
  have sub := sorted_sublist_of_subset P S hp hs members
  have hnew (i : Nat) (hi : i∈S) (hn : i∉P) : 2*R+2≤i := by
    apply Nat.le_of_not_gt
    intro hlt
    have e := congrArg (fun n : Nat => n.testBit i) hmod
    have := (testBit_mask_iff S hs i).mpr hi
    have hn' : ¬(mask P).testBit i=true := fun h => hn ((testBit_mask_iff P hp i).mp h)
    simp [Nat.testBit_mod_two_pow,hlt,this,hn'] at e
  have ha := extra_sum sub (hs.imp (fun h => Nat.ne_of_lt h)) (2*R+2) hnew
  have h4 (U : List Nat) (h : ∀ j∈U,R≤j) : ∀ x∈weights U,4≤x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans hr2 (h j hj))
  have hl := sub.length_le
  by_cases high : T.length≤S.length
  · have mult := Nat.mul_le_mul_left (2*R+2) (show T.length-P.length≤S.length-P.length by omega)
    have sum : T.sum+T.length≤S.sum := by omega
    have prod : 2^(weights T).length*(weights T).prod≤(weights S).prod := by
      rw [weights_prod,weights_prod,←Nat.pow_add]
      simpa [weights,Nat.add_comm] using Nat.pow_le_pow_right (by decide : 0<2) sum
    have h := RunLeading.no_equal_moments _ _ (h4 T hr) (by simpa [weights] using hm)
      (by simpa [weights] using high) prod
    omega
  · have hc : P.length=S.length := by omega
    have ep : P=S := sub.eq_of_length (by omega)
    subst P
    have prod : (weights S).prod≤(weights T).prod := by
      rw [weights_prod,weights_prod]
      exact Nat.pow_le_pow_right (by decide) small
    have h := small_product _ _ (h4 S hS) (by simpa [weights] using hm)
      (by simpa [weights] using (show S.length≤T.length by omega)) prod
    omega
#print axioms up_to_two_missing
end AdjacentMoments.RunMasks
