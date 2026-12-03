private lemma coveredAction_sound (d : Nat) (act : Action) (c : Nat → Bool)
    (forced left right : Nat → Nat → Bool) (hAct : act.Sound c)
    (ok : ∀ k : Fin (2^(d+1)),
      pathAction act k.val (forced k.val) (left (k.val/2)) (right (k.val/2)) = true)
    (hForced : ∀ p, HasRed c p → (∀ k : Fin (2^(d+1)), forced k.val p = true) → False)
    (hLeft : ∀ p, HasRed c p → (∀ k : Fin (2^d), left k.val p = true) → False)
    (hRight : ∀ p, ¬ HasRed c p → (∀ k : Fin (2^d), right k.val p = true) → False) : False := by
  cases act with
  | unknown => exact Bool.noConfusion (ok ⟨0, by positivity⟩)
  | conflict _ _ => exact hAct
  | forced _ _ p => exact hForced p hAct (fun k => ok k)
  | splitAt p =>
    by_cases hp : HasRed c p
    · apply hLeft p hp
      intro k
      have hk := k.isLt
      have bound : 2*k.val < 2^(d+1) := by rw [pow_succ]; omega
      have h := ok ⟨2*k.val, bound⟩
      change (if (2*k.val)%2 = 0 then left ((2*k.val)/2) p
              else right ((2*k.val)/2) p) = true at h
      rw [if_pos (show (2*k.val)%2 = 0 by omega), show (2*k.val)/2 = k.val by omega] at h
      exact h
    · apply hRight p hp
      intro k
      have hk := k.isLt
      have bound : 2*k.val+1 < 2^(d+1) := by rw [pow_succ]; omega
      have h := ok ⟨2*k.val+1, bound⟩
      change (if (2*k.val+1)%2 = 0 then left ((2*k.val+1)/2) p
              else right ((2*k.val+1)/2) p) = true at h
      rw [if_neg (show ¬ (2*k.val+1)%2 = 0 by omega), show (2*k.val+1)/2 = k.val by omega] at h
      exact h

private lemma cover_sound (n d : Nat) (s : State) (i : Nat)
    (ok : ∀ k : Fin (2^d), checkPath n d k.val s i = true) : Closed s := by
  induction n generalizing d s i with
  | zero => exact False.elim (Bool.noConfusion (ok ⟨0, by positivity⟩))
  | succ n ih =>
    cases d with
    | zero =>
      exact check_sound (n+1) s i (ok ⟨0, by decide⟩)
    | succ d =>
      intro c hr hb hc
      exact coveredAction_sound d (nextAction s i) c
        (fun k p => checkPath n (d+1) k (choose s p) i)
        (fun k p => checkPath n d k (choose s p) (2*i+1))
        (fun k p => checkPath n d k (erase s p) (2*i+2))
        (nextAction_sound s i c hc hb) (fun k => ok k)
        (fun p hp hs => ih (d+1) (choose s p) i hs c hr hb (choose_compatible hc hr hp))
        (fun p hp hs => ih d (choose s p) (2*i+1) hs c hr hb (choose_compatible hc hr hp))
        (fun p hp hs => ih d (erase s p) (2*i+2) hs c hr hb (erase_compatible hc hp))

