import MultiSectorDP
import MultiSectorLinear
import MultiSectorResidues
import MultiSectorWitness

/-! Sharp multi-sector deficit bounds for normalized powers of 2 and 53. -/
namespace MultiSectorMinimum

open MultiSectorWitness (minimum)

def deficit (xs : List (Nat × Nat)) : Nat := (xs.map Prod.fst).sum
def width (xs : List (Nat × Nat)) : Nat := (xs.map Prod.snd).sum

/-- Each pair is (deficit, binary exponent). The individual lower bounds
and the strict product cap are written using natural numbers only. -/
def Admissible (xs : List (Nat × Nat)) : Prop :=
  (∀ x ∈ xs, 53^x.1 < 2^x.2) ∧
    MultiSectorLinear.den * 2^(width xs) < MultiSectorLinear.num * 53^(deficit xs)

private theorem table : ∀ r : Fin 17,
    minimum r.val ≤ 6704 ∧
    minimum r.val ≤ MultiSectorDP.minCost r.val 15 ∧
    minimum r.val ≤ max 2492 (MultiSectorDP.minCost r.val 16) := by
  decide +kernel

/-- Every tuple satisfying the true joint cap has at least the tabulated
deficit. No ordering or least-width condition on the tuple is required. -/
theorem lower (xs : List (Nat × Nat)) (hr : xs.length ≤ 16) (h : Admissible xs) :
    minimum xs.length ≤ deficit xs := by
  obtain ⟨limit, small, large⟩ := table ⟨xs.length, by omega⟩
  change minimum xs.length ≤ max 2492 (MultiSectorDP.minCost xs.length 16) at large
  by_cases hbig : 6704 ≤ deficit xs
  · exact Nat.le_trans limit hbig
  have hpos := fun x hx => MultiSectorLinear.weight_pos (h.1 x hx)
  obtain ⟨ws, hl, hp, he, hc⟩ := MultiSectorResidues.decompose xs hpos
  change ws.sum + 4021*deficit xs = 702*width xs at he
  change (ws.map MultiSectorDP.cost).sum ≤ deficit xs at hc
  have htotal := MultiSectorLinear.weight_budget16 (by omega : deficit xs ≤ 6703) h.2
  have w16 : ws.sum ≤ 16 := by omega
  have w15 : deficit xs ≤ 1790 → ws.sum ≤ 15 := by
    intro hd
    have := MultiSectorLinear.weight_budget15 hd h.2
    omega
  by_cases hd : deficit xs < 2492
  · have allowed := MultiSectorResidues.low_budget he w16 w15 hd
    have bound := MultiSectorDP.weight_list_bound ws 15 (by decide) hp allowed
    rw [hl] at bound
    exact Nat.le_trans small (Nat.le_trans bound hc)
  · have bound := MultiSectorDP.weight_list_bound ws 16 (by decide) hp w16
    rw [hl] at bound
    have both := Nat.le_trans bound hc
    omega

/-- The minimum is attained by the specified least binary powers. -/
theorem attainable (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 16) :
    ∃ xs : List (Nat × Nat), xs.length = r ∧ deficit xs = minimum r ∧ Admissible xs := by
  obtain ⟨ds, len, total, gap, _, cap⟩ := MultiSectorWitness.attains r lo hi
  let xs := ds.map (fun d => (d, MultiSectorWitness.binaryWidth d))
  have hd : deficit xs = ds.sum := by simp [deficit, xs, List.map_map, Function.comp_def]
  have hw : width xs = (ds.map MultiSectorWitness.binaryWidth).sum := by
    simp [width, xs, List.map_map, Function.comp_def]
  refine ⟨xs, by simpa [xs] using len, hd.trans total, ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hmem, rfl⟩ := List.mem_map.mp hx
    exact (gap d hmem).2.2
  · rw [hd,hw]
    exact cap

/-- A characterization of the sharp lower bound, for any proposed bound m.
It combines the universal exclusion with a witness at exactly the minimum. -/
theorem greatest_lower_bound {r m : Nat} (lo : 1 ≤ r) (hi : r ≤ 16) :
    (∀ xs : List (Nat × Nat), xs.length = r → Admissible xs → m ≤ deficit xs) ↔
      m ≤ minimum r := by
  constructor
  · intro h
    obtain ⟨xs, len, d, adm⟩ := attainable r lo hi
    simpa [d] using h xs len adm
  · intro h xs len adm
    have hl := lower xs (len ▸ hi) adm
    simpa [len] using Nat.le_trans (len ▸ h : m ≤ minimum xs.length) hl

end MultiSectorMinimum
