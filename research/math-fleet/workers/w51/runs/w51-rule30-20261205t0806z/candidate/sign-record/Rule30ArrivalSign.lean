import Rule30MirrorFirst

/-!
# Recognizing the sign of a Rule 30 site from seven first-arrival readings

Troy Lowry and OpenAI Codex proved the eighteen-tick bound for mirror sites
using periodic edge windows in Rule30ColumnSeparation (R30-20261024-ad6cac).
The binary cube of @AIOvernight, Claude and OpenAI Codex gives a different
selection of readings that decodes eastern coordinates (R30-20261103-84a42c).

Here the two sites may have unrelated radii, and every site's clock begins
at its own first black cell. Five seven-bit patterns identify the western
sites. Every eastern site and the origin avoid those patterns.
-/

namespace W51.ArrivalSign

def samples : List ℕ := [3, 5, 8, 12, 14, 16, 18]

/-- Read the listed ages from least significant to most significant. -/
def code (f : ℕ → Bool) : ℕ :=
  (if f 3 then 1 else 0) + (if f 5 then 2 else 0) + (if f 8 then 4 else 0) +
    (if f 12 then 8 else 0) + (if f 14 then 16 else 0) +
    (if f 16 then 32 else 0) + (if f 18 then 64 else 0)

private def westernCode (n : ℕ) : Bool :=
  n == 12 || n == 59 || n == 76 || n == 103 || n == 120

def readsWest (f : ℕ → Bool) : Bool := westernCode (code f)

private theorem flag_congr (f g : ℕ → Bool) (h : ∀ r ∈ samples, f r = g r) :
    readsWest f = readsWest g := by
  apply congrArg westernCode
  unfold code
  rw [h 3 (by decide), h 5 (by decide), h 8 (by decide), h 12 (by decide),
    h 14 (by decide), h 16 (by decide), h 18 (by decide)]

private theorem sample_bound {r : ℕ} (hr : r ∈ samples) : r < 19 := by
  simp only [samples, List.mem_cons, List.not_mem_nil, or_false] at hr
  omega

private def leftRead (d r : ℕ) : Bool := (FirstDiscrepancy.front (d+r)).testBit r
private def rightRead (d r : ℕ) : Bool := (MirrorFirst.front (d+r)).testBit r

private theorem left_physical (d r : ℕ) (hr : r < 19) :
    leftRead d r = Rule30.state (d+r) (-(d : ℤ)) := by
  rw [leftRead, FirstDiscrepancy.accurate _ _ hr]
  unfold FrozenCorrection.west
  exact congrArg (Rule30.state (d+r)) (by omega)

private theorem right_physical (d r : ℕ) (hr : r < 19) :
    rightRead d r = Rule30.state (d+r) (d : ℤ) := by
  rw [rightRead, MirrorFirst.accurate _ _ hr]
  unfold DyadicAncestors.actual
  exact congrArg (Rule30.state (d+r)) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem left_table : ∀ d : Fin 24, 0 < d.val → readsWest (leftRead d.val) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem right_table : ∀ d : Fin 256, readsWest (rightRead d.val) = false := by
  decide +kernel

private theorem left_correct (d : ℕ) (positive : 0 < d) : readsWest (leftRead d) = true := by
  by_cases early : d < 24
  · exact left_table ⟨d,early⟩ positive
  · let e := 20+d%4
    have same (r : ℕ) : leftRead d r = leftRead e r := by
      have times : d+r = (e+r)+((d-20)/4)*4 := by dsimp [e]; omega
      unfold leftRead
      rw [times, FirstDiscrepancy.repeat_blocks (e+r) ((d-20)/4) (by dsimp [e]; omega)]
    exact (flag_congr _ _ (fun r _ => same r)).trans
      (left_table ⟨e, by dsimp [e]; omega⟩ (by dsimp [e]; omega))

private theorem right_correct (d : ℕ) : readsWest (rightRead d) = false := by
  have blocks (t m : ℕ) : MirrorFirst.front (t+m*256) = MirrorFirst.front t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, MirrorFirst.front_period, ih]
  have same (r : ℕ) : rightRead d r = rightRead (d%256) r := by
    unfold rightRead
    rw [show d+r = (d%256+r)+(d/256)*256 by omega, blocks]
  exact (flag_congr _ _ (fun r _ => same r)).trans (right_table ⟨d%256, by omega⟩)

theorem western (d : ℕ) (positive : 0 < d) :
    readsWest (fun r => Rule30.state (d+r) (-(d : ℤ))) = true :=
  (flag_congr _ _ (fun r hr => (left_physical d r (sample_bound hr)).symm)).trans
    (left_correct d positive)

theorem eastern (d : ℕ) : readsWest (fun r => Rule30.state (d+r) (d : ℤ)) = false :=
  (flag_congr _ _ (fun r hr => (right_physical d r (sample_bound hr)).symm)).trans
    (right_correct d)

/-- Sign determination from one local record without the site's radius. -/
theorem sign (z : ℤ) :
    readsWest (fun r => Rule30.state (z.natAbs+r) z) = decide (z < 0) := by
  cases z with
  | ofNat d => simpa using eastern d
  | negSucc d => simpa using western (d+1) (by omega)

/-- Every western and every nonnegative site disagree at one of seven
specified ages after their respective first arrivals. -/
theorem opposite_signs (w e : ℕ) (hw : 0 < w) : ∃ r ∈ samples,
    Rule30.state (w+r) (-(w : ℤ)) ≠ Rule30.state (e+r) (e : ℤ) := by
  classical
  by_contra! none
  have same := flag_congr _ _ none
  rw [western w hw, eastern e] at same
  contradiction

/-- The uniform endpoint age eighteen is sharp even when all earlier
observations are available. -/
theorem agrees_through_seventeen (r : ℕ) (early : r < 18) :
    Rule30.state (256+r) (-256) = Rule30.state (256+r) 256 :=
  (MirrorFirst.sharp_on_multiples 0 r (by omega)).mpr early

end W51.ArrivalSign
