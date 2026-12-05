import Private17

/-! Near the left boundary, a private progression yields a canonical choice among seventeen differences. -/
namespace Green17Private

theorem forward_ray (r : Nat → Bool) (p : Nat) (priv : PrivateRow r p) :
    ∃ d : Nat, 0<d ∧ d≤17 ∧ p%d+16*d<278 ∧ ∀ h : Nat, 0<h → h+p/d≤16 → r (p+h*d)=false := by
  obtain ⟨a,d,dp,room,⟨j,hj,atp⟩,uniqueRed⟩ := priv
  have jd : j≤p/d := (Nat.le_div_iff_mul_le dp).mpr (by omega)
  have divmod : p%d+(p/d)*d=p := by simpa only [Nat.mul_comm d (p/d)] using Nat.mod_add_div p d
  have product := Nat.mul_le_mul_right d jd
  have rem : p%d≤a := by omega
  refine ⟨d,dp,by omega,by omega,?_⟩
  intro h positive reach
  have fit : j+h<17 := by omega
  have step : a+(j+h)*d=p+h*d := by rw [Nat.add_mul]; omega
  cases bit : r (p+h*d) with
  | false => rfl
  | true =>
    have forced := uniqueRed (j+h) fit (by rwa [step])
    have delta := Nat.mul_pos positive dp
    omega

theorem initial_red_ray (r : Nat → Bool) (priv : PrivateRow r 0) :
    ∃ d : Nat, 0<d ∧ d≤17 ∧ ∀ h : Nat, 0<h → h≤16 → r (h*d)=false := by
  obtain ⟨d,pos,bound,_,ray⟩ := forward_ray r 0 priv
  exact ⟨d,pos,bound,by simpa only [Nat.zero_div,Nat.add_zero,Nat.zero_add] using ray⟩

theorem first_red_row (r : Nat → Bool) (p : Nat) (small : p≤16)
    (before : ∀ i : Nat, i<p → r i=false) (priv : PrivateRow r p) :
    ∃ d : Nat, 0<d ∧ d≤17 ∧ p%d+16*d<278 ∧
      (∃ k : Nat, k<17 ∧ p%d+k*d=p) ∧
      ∀ j : Nat, j<17 → p%d+j*d≠p → r (p%d+j*d)=false := by
  obtain ⟨d,dp,bound,ok,ray⟩ := forward_ray r p priv
  have divmod : p%d+(p/d)*d=p := by simpa only [Nat.mul_comm d (p/d)] using Nat.mod_add_div p d
  have contains : p/d≤16 := Nat.le_trans (Nat.div_le_self p d) small
  refine ⟨d,dp,bound,ok,⟨p/d,by omega,divmod⟩,?_⟩
  intro j lim neq
  by_cases lt : j<p/d
  · have mul := Nat.mul_lt_mul_of_pos_right lt dp
    exact before _ (by omega)
  · have high : p/d<j := by
      by_contra bad
      have equal : j=p/d := by omega
      exact neq (by simpa only [equal] using divmod)
    have mul := Nat.sub_mul j (p/d) d
    have pbound := Nat.mul_le_mul_right d (show p/d≤j by omega)
    have same : p%d+j*d=p+(j-p/d)*d := by omega
    rw [same]
    exact ray _ (by omega) (by omega)

#print axioms forward_ray
#print axioms initial_red_ray
#print axioms first_red_row
end Green17Private
