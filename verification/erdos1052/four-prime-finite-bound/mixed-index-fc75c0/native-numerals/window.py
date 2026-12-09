from pathlib import Path
import json
b=Path(__file__).resolve().parent
rows=json.loads((b/'rows.json').read_text())
inds=[w['r'] for w in rows if not w['p']]
whole=sorted([*inds,2659]);front=[r for r in inds if r<2659];after=[r for r in inds if r>2659]
d= 'import ResidualNumeralRules\n\nnamespace ResidualNumerals\n\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 20000\n\n'
d+=f'def singleIndices : List Nat :=\n  {inds}\n\ndef completeIndices : List Nat :=\n  {whole}\n\n'
d+='''/-- Trial division by all candidate divisors between 2 and 64. -/
def windowFlag (n : Nat) : Bool :=
  (List.range 63).all (fun j => n % (j + 2) != 0)

/-- Sixteen consecutive integers congruent to three modulo eight, beginning at
131 plus 128 times the block number, filtered by trial division. -/
def block (b : Nat) : List Nat :=
  ((List.range 16).map (fun j => 131 + 8*(16*b+j))).filter windowFlag

'''
for i in range(31):
    actual=[r for r in whole if 131+128*i<=r<131+128*(i+1)]
    d+=f'theorem block_{i} : block {i} = {actual} := by decide +kernel\n'
d+='\n/-- The complete arithmetic sieve across all 496 candidate indices. -/\n'
d+='theorem exact_window : (List.range 31).flatMap block = completeIndices := by\n'
d+=f'  change ({list(range(31))} : List Nat).flatMap block = completeIndices\n'
d+='  simp only [List.flatMap_cons, List.flatMap_nil, '+', '.join(f'block_{i}' for i in range(31))+']\n  rfl\n\n'
d+='''theorem window_membership {r : Nat} (h : r ∈ completeIndices) : r ∈ singleIndices ∨ r = 2659 := by
'''
d+=f'  have he : completeIndices = ({front} : List Nat) ++ 2659 :: {after} := by rfl\n'
d+=f'  have hs : singleIndices = ({front} : List Nat) ++ {after} := by rfl\n'
d+='''  rw [he] at h
  rw [hs]
  rcases List.mem_append.mp h with hl | hr
  · exact Or.inl (List.mem_append.mpr (Or.inl hl))
  · rcases List.mem_cons.mp hr with eq | hr
    · exact Or.inr eq
    · exact Or.inl (List.mem_append.mpr (Or.inr hr))

/-- Every prime with the specified size and residue is accounted for. The
divisor characterization states primality directly over natural numbers. -/
theorem prime_coverage {r : Nat} (lo : 131 ≤ r) (hi : r ≤ 4096)
    (res : r % 8 = 3) (prime : ∀ d : Nat, d ∣ r → d = 1 ∨ d = r) :
    r ∈ singleIndices ∨ r = 2659 := by
  have hw : windowFlag r = true := by
    apply List.all_eq_true.mpr
    intro j h
    have hj := List.mem_range.mp h
    have hn : r % (j+2) ≠ 0 := by
      intro he
      rcases prime _ (Nat.dvd_iff_mod_eq_zero.mpr he) with h | h <;> omega
    simpa using hn
  let t := (r-131)/8
  have hr : 131 + 8 * (16*(t/16) + t%16) = r := by dsimp [t]; omega
  have hb : t/16 ∈ List.range 31 := by apply List.mem_range.mpr; dsimp [t]; omega
  have hj : t%16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  apply window_membership
  rw [← exact_window]
  apply List.mem_flatMap.mpr
  refine ⟨t/16, hb, List.mem_filter.mpr ⟨?_, hw⟩⟩
  exact List.mem_map.mpr ⟨t%16, hj, hr⟩

theorem row_count : singleIndices.length = 137 := by decide +kernel
#print axioms exact_window
#print axioms prime_coverage
#print axioms row_count
end ResidualNumerals
'''
(b/'ResidualNumeralWindow.lean').write_text(d)
