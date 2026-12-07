private inductive Rack where
  | leaf (c : Clause)
  | node (half : Nat) (lo hi : Rack)

private def rackRead : Rack → Nat → Clause
  | .leaf c, _ => c
  | .node half lo hi, i => if i < half then rackRead lo i else rackRead hi (i - half)

private def rackGood (v : Nat → Bool) : Rack → Prop
  | .leaf c => c.Holds v
  | .node _ lo hi => rackGood v lo ∧ rackGood v hi

private theorem rackRead_sound {v} (t : Rack) (h : rackGood v t) (i : Nat) :
    (rackRead t i).Holds v := by
  induction t generalizing i with
  | leaf => exact h
  | node half lo hi il ir =>
    by_cases e : i < half
    · simpa [rackRead, e] using il h.1 i
    · simpa [rackRead, e] using ir h.2 (i - half)

private def growRack : Nat → Nat → Nat → Rack
  | 0, first, m => .leaf (if m % 2 = 0 then taut else indexClause first)
  | k + 1, first, m =>
    if m = 0 then .leaf taut else
      let half := 1 <<< k
      .node half (growRack k first (m % (1 <<< half)))
        (growRack k (first + half) (m >>> half))

private theorem growRack_sound {v} (h : ∀ j, (indexClause j).Holds v) (k first m : Nat) :
    rackGood v (growRack k first m) := by
  induction k generalizing first m with
  | zero =>
    change (if m % 2 = 0 then taut else indexClause first).Holds v
    split
    · exact holds_taut v
    · exact h first
  | succ k ih =>
    simp only [growRack]
    split
    · exact holds_taut v
    · exact ⟨ih _ _, ih _ _⟩

private structure CertifiedRack where
  value : Rack
  sound : ∀ v, (∀ j, (indexClause j).Holds v) → rackGood v value

private def makeRack (first mask : Nat) (t : {r : Rack // r = growRack 9 first mask}) :
    CertifiedRack := ⟨t.val, fun _ h => t.property.symm ▸ growRack_sound h 9 first mask⟩

private def blankRack : CertifiedRack := ⟨.leaf taut, fun v _ => holds_taut v⟩

private def joinRack (half : Nat) (lo hi : CertifiedRack) : CertifiedRack :=
  ⟨.node half lo.value hi.value, fun v h => ⟨lo.sound v h, hi.sound v h⟩⟩

