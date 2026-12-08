namespace E138Regularity.PhysicalProbeSampling

/-- A rank drop chooses its own bounded positive multiplier. At each
lift the integer witness is multiplied and at most one unit of error is
added. No loss in the original horizon or the initial radius is hidden
in the induction. -/
theorem core_short_recurrence_descent
    (State : Nat → Type) (horizon : {r : Nat} → State r → Nat)
    (hit : {r : Nat} → State r → Nat → Nat → Prop) (radius : Nat)
    (terminal : ∀ S : State 0, ∃ n, 0<n ∧ n≤horizon S ∧ hit S n radius)
    (drop : ∀ r (S : State (r+1)),
      (∃ n, 0<n ∧ n≤horizon S ∧ hit S n radius) ∨
      ∃ (T : State r) (q : Nat), 0<q ∧ q*horizon T≤horizon S ∧
        ∀ n e, 0<n → n≤horizon T → hit T n e → hit S (q*n) (e+1)) :
    ∀ r (S : State r), ∃ n e, 0<n ∧ n≤horizon S ∧ e≤radius+r ∧ hit S n e := by
  intro r
  induction r with
  | zero =>
    intro S
    obtain ⟨n,pos,cap,good⟩ := terminal S
    exact ⟨n,radius,pos,cap,Nat.le_refl _,good⟩
  | succ r ih =>
    intro S
    cases drop r S with
    | inl direct =>
      obtain ⟨n,pos,cap,good⟩ := direct
      exact ⟨n,radius,pos,cap,Nat.le_add_right _ _,good⟩
    | inr descend =>
      obtain ⟨T,q,qp,room,lift⟩ := descend
      obtain ⟨n,e,np,cap,error,good⟩ := ih T
      exact ⟨q*n,e+1,Nat.mul_pos qp np,Nat.le_trans (Nat.mul_le_mul_left q cap) room,
        Nat.succ_le_succ error,lift n e np cap good⟩

end E138Regularity.PhysicalProbeSampling
