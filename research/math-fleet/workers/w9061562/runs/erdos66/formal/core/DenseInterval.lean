import Init

namespace Erdos66Dense

/-- Test the actual first partner n-b, including its sum so subtraction cannot truncate silently. -/
def hasDensePartner (Y W n b : Nat) : Bool :=
  decide (Y < n-b ∧ n-b ≤ Y+W ∧ n-b+b = n)

/-- All ordered pairs whose first entry is in [Y+1,Y+W] and second entry comes from B. -/
def mixedPairs (Y W n : Nat) (B : List Nat) : List (Nat × Nat) :=
  ((B.filter (hasDensePartner Y W n)).map (fun b => (n-b,b)))

/-- This formula is valid for all natural parameters, including empty intervals. -/
theorem partner_iff (Y W n b : Nat) :
    (Y < n-b ∧ n-b ≤ Y+W ∧ n-b+b = n) ↔
    (n-(Y+W) ≤ b ∧ b+Y < n) := by omega

/-- The enumeration tests precisely the full first-partner predicate. -/
theorem mem_mixedPairs (Y W n a b : Nat) (B : List Nat) :
    (a,b) ∈ mixedPairs Y W n B ↔ b ∈ B ∧ Y < a ∧ a ≤ Y+W ∧ a+b=n := by
  constructor
  · intro hp
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hp
    have hzb : z = b := congrArg Prod.snd he
    subst z
    have ha : n-b=a := congrArg Prod.fst he
    obtain ⟨hb,hp'⟩ := List.mem_filter.mp hz
    have h : Y < n-b ∧ n-b ≤ Y+W ∧ n-b+b=n := by
      simpa [hasDensePartner] using hp'
    exact ⟨hb, by omega, by omega, by omega⟩
  · rintro ⟨hb, hy, hw, hs⟩
    have ha : n-b=a := by omega
    apply List.mem_map.mpr
    refine ⟨b,List.mem_filter.mpr ⟨hb,?_⟩,?_⟩
    · simp [hasDensePartner, ha, hy, hw, hs]
    · exact Prod.ext ha rfl

/-- The second entry recovers the sparse input, so distinct inputs produce distinct pairs. -/
theorem densePartner_injective (n a b : Nat) (h : (n-a,a) = (n-b,b)) : a=b :=
  congrArg Prod.snd h

/-- Exact mixed count for every finite input list. For a duplicate-free list this is a set count. -/
theorem mixedCount_total (Y W n : Nat) (B : List Nat) :
    (mixedPairs Y W n B).length =
      (B.filter (fun b => decide (n-(Y+W) ≤ b ∧ b+Y<n))).length := by
  have guard : hasDensePartner Y W n =
      (fun b => decide (n-(Y+W) ≤ b ∧ b+Y<n)) := by
    funext b
    simp only [hasDensePartner, partner_iff]
  simp only [mixedPairs, List.length_map, guard]

/-- The usual closed upper endpoint is valid as soon as Y<n. -/
theorem mixedCount_closed (Y W n : Nat) (B : List Nat) (h : Y<n) :
    (mixedPairs Y W n B).length =
      (B.filter (fun b => decide (n-(Y+W) ≤ b ∧ b≤n-Y-1))).length := by
  have e (b : Nat) : (n-(Y+W) ≤ b ∧ b+Y<n) ↔ (n-(Y+W) ≤ b ∧ b≤n-Y-1) := by omega
  rw [mixedCount_total]
  simp only [e]

theorem mixedCount_at_or_above_seed (Y W n : Nat) (B : List Nat)
    (width : 0<W) (atOrAbove : Y+W≤n) :
    (mixedPairs Y W n B).length =
      (B.filter (fun b => decide (n-(Y+W) ≤ b ∧ b≤n-Y-1))).length :=
  mixedCount_closed Y W n B (by omega)

/-- At n=Y and W=0 the truncated closed interval would otherwise spuriously include zero. -/
example : (mixedPairs 3 0 3 [0]).length = 0 ∧
    ([0].filter (fun b : Nat => decide (3-(3+0)≤b ∧ b≤3-3-1))).length=1 := by decide

end Erdos66Dense

#print axioms Erdos66Dense.mem_mixedPairs
#print axioms Erdos66Dense.densePartner_injective
#print axioms Erdos66Dense.mixedCount_total
#print axioms Erdos66Dense.mixedCount_closed
#print axioms Erdos66Dense.mixedCount_at_or_above_seed
