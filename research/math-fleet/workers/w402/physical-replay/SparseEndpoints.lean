import HybridEndpoints

/-! Enumerate set bits from largest to smallest without allocating all candidate labels. -/

namespace W402.EndpointMasks

def foldBits (n : Nat) (value : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, mask =>
    if mask = 0 then 0 else
      let i := mask.log2
      let rest := foldBits n value fuel (mask % 2^i)
      if i < n then value i ||| rest else rest

theorem foldBits_sound (n : Nat) (value : Nat → Nat) (fuel mask last : Nat)
    (hit : (foldBits n value fuel mask).testBit last = true) :
    ∃ i, i < n ∧ mask.testBit i = true ∧ (value i).testBit last = true := by
  induction fuel generalizing mask with
  | zero => simp [foldBits] at hit
  | succ fuel ih =>
    by_cases empty : mask = 0
    · simp [foldBits, empty] at hit
    have keep (rest : (foldBits n value fuel (mask % 2^mask.log2)).testBit last = true) :
        ∃ i, i < n ∧ mask.testBit i = true ∧ (value i).testBit last = true := by
      obtain ⟨i, hi, bit, pick⟩ := ih _ rest
      rw [Nat.testBit_mod_two_pow] at bit
      exact ⟨i,hi,(Bool.and_eq_true_iff.mp bit).2,pick⟩
    by_cases inside : mask.log2 < n
    · simp only [foldBits, if_neg empty, if_pos inside, Nat.testBit_or, Bool.or_eq_true_iff] at hit
      rcases hit with single | rest
      · exact ⟨mask.log2, inside, Nat.testBit_log2 empty, single⟩
      · exact keep rest
    · exact keep (by simpa only [foldBits, if_neg empty, if_neg inside] using hit)

def sparseExpand (n : Nat) (rows : Nat → Nat) (mask : Nat) : Nat := foldBits n rows n mask

private theorem sparse_expand_sound (n : Nat) (rows : Nat → Nat) (mask last : Nat)
    (hit : (sparseExpand n rows mask).testBit last = true) :
    (expand n rows mask).testBit last = true :=
  (expand_iff _ _ _ _).mpr (foldBits_sound _ _ _ _ _ hit)

def sparsePruned (n : Nat) (rows : Nat → Nat) (layer : Nat → Nat → Nat) (targets : Nat) :
    Nat → Nat → Nat → Nat
  | 0, x, used => sparseExpand n rows (without (rows x &&& layer 1 x) used) &&& without targets used
  | k+1, x, used => foldBits n (fun y => sparsePruned n rows layer targets k y (used ||| 2^y)) n
      (without (rows x &&& layer (k+2) x) used)

theorem sparsePruned_sound (n : Nat) (rows : Nat → Nat) (layer : Nat → Nat → Nat) (targets : Nat)
    (k x used last : Nat) (hit : (sparsePruned n rows layer targets k x used).testBit last = true) :
    (pruned n rows layer targets k x used).testBit last = true := by
  induction k generalizing x used with
  | zero =>
    rw [sparsePruned, Nat.testBit_and] at hit
    obtain ⟨walk, eligible⟩ := Bool.and_eq_true_iff.mp hit
    change (lastTwo n rows x used targets (layer 1 x)).testBit last = true
    rw [lastTwo, Nat.testBit_and]
    exact Bool.and_eq_true_iff.mpr ⟨sparse_expand_sound _ _ _ _ walk, eligible⟩
  | succ k ih =>
    change (foldBits _ _ _ _).testBit last = true at hit
    obtain ⟨y, bounded, first, rest⟩ := foldBits_sound _ _ _ _ _ hit
    change (unionMasks _).testBit last = true
    exact (member_unionMasks _ _).mpr ⟨_, List.mem_map.mpr ⟨y,
      List.mem_filter.mpr ⟨List.mem_range.mpr bounded, first⟩,rfl⟩, ih _ _ rest⟩

private def sparseCached (n : Nat) (rows : Nat → Nat) (start targets depth : Nat) : Nat :=
  let layers := (List.range (depth+1)).scanl (fun acc _ => without (sparseExpand n rows acc) (2^start)) targets
  sparsePruned n rows (fun left _ => layers[left]?.getD 0) targets depth start (2^start)

def sparseHybrid (n : Nat) (rows : Nat → Nat) (start targets sevenMask fifteenMask : Nat) : Nat :=
  let three := sparseExpand n rows (sparseExpand n rows (rows start)) &&& targets
  let seven := without (targets &&& sevenMask) three
  let middle := if seven = 0 then 0 else sparseCached n rows start seven 5
  let fifteen := without (targets &&& fifteenMask) (three ||| middle)
  let last := if fifteen = 0 then 0 else sparseCached n rows start fifteen 13
  three ||| middle ||| last

private theorem sparse_cached_sound (n : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (sound : ∀ u v, v < n → (rows u).testBit v = true → v ∈ neighbors u)
    (loopless : ∀ v, v ∉ neighbors v) {start targets depth last : Nat} (inside : last < n)
    (hit : (if targets = 0 then 0 else sparseCached n rows start targets depth).testBit last = true) :
    (endpoints neighbors (depth+2) start (2^start)).testBit last = true := by
  by_cases empty : targets = 0
  · simp [empty] at hit
  · rw [if_neg empty] at hit
    exact pruned_sound n rows neighbors _ targets sound loopless depth start _ last inside
      (sparsePruned_sound n rows _ targets depth start _ last hit)

theorem sparseHybrid_sound (n : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (sound : ∀ u v, v < n → (rows u).testBit v = true → v ∈ neighbors u)
    (loopless : ∀ v, v ∉ neighbors v) {start targets sevenMask fifteenMask last : Nat}
    (inside : last < n) (different : start ≠ last) (nonedge : last ∉ neighbors start)
    (hit : (sparseHybrid n rows start targets sevenMask fifteenMask).testBit last = true) :
    (endpoints neighbors 3 start (2^start)).testBit last = true ∨
    (endpoints neighbors 7 start (2^start)).testBit last = true ∨
    (endpoints neighbors 15 start (2^start)).testBit last = true := by
  unfold sparseHybrid at hit
  simp only [Nat.testBit_or, Bool.or_eq_true_iff] at hit
  rcases hit with (short | middle) | long
  · rw [Nat.testBit_and] at short
    obtain ⟨u, hu, first, lastStep⟩ := foldBits_sound _ _ _ _ _ (Bool.and_eq_true_iff.mp short).1
    obtain ⟨v, hv, startStep, between⟩ := foldBits_sound _ _ _ _ _ first
    exact Or.inl (path_three_of_steps neighbors start last loopless different nonedge
      (sound _ _ hv startStep) (sound _ _ hu between) (sound _ _ inside lastStep))
  · exact Or.inr (Or.inl (sparse_cached_sound n rows neighbors sound loopless (depth:=5) inside middle))
  · exact Or.inr (Or.inr (sparse_cached_sound n rows neighbors sound loopless (depth:=13) inside long))

end W402.EndpointMasks

#print axioms W402.EndpointMasks.foldBits_sound
#print axioms W402.EndpointMasks.sparsePruned_sound
#print axioms W402.EndpointMasks.sparseHybrid_sound
