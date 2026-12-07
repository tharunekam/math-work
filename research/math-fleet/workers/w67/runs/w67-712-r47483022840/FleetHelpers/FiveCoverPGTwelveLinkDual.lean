import Mathlib

/-! Exact weighted terminal link table for twelve missing PG triples,
native seed 63193207. The geometry and completeness of the prefix
enumeration remain independent obligations. -/
namespace FleetHelpers.FiveCoverPGTwelveLinkDual

def rowMasks : Array Nat := #[58, 71, 85, 92, 156, 202, 226, 282, 300, 305, 390, 420, 464, 523, 554, 646, 649, 688, 836, 864, 1065, 1093, 1188, 1218, 1224, 1283, 1297, 1316, 1553, 1601, 1608, 2100, 2130, 2145, 2152, 2209, 2433, 2563, 2566, 3092, 3138, 3144, 3208, 3840, 4109, 4131, 4177, 4184, 4193, 4230, 4304, 4544, 4620, 4656, 4752, 5154, 5156, 5250, 5378, 5408, 5648, 5888, 6162, 6240, 6408, 6660, 6784, 6912]
def pairMasks : Array Nat := #[3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 384, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6144]
def weights : Array Nat := #[2, 5, 2, 1, 3, 1, 2, 8, 3, 4, 3, 1, 1, 1, 5, 2, 5, 5, 6, 4, 2, 2, 4, 2, 2, 3, 3, 3, 4, 2, 4, 4, 5, 1, 4, 5, 6, 5, 3, 6, 1, 2, 4, 2, 8, 3, 3, 1, 2, 2, 3, 4, 1, 2, 3, 4, 2, 3, 2, 1, 3, 1, 2, 3, 5, 3, 1, 2]

def hit (q : Fin 68) (p : Fin 78) : Bool :=
  (rowMasks[q.val]! &&& pairMasks[p.val]!) == pairMasks[p.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem load_bound :
    ∀ p : Fin 78, (∑ q : Fin 68, if hit q p then weights[q.val]! else 0) ≤ 17 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight_total : (∑ q : Fin 68, weights[q.val]!) = 207 := by
  decide +kernel

theorem no_twelve (S : Finset (Fin 78)) (hs : S.card ≤ 12)
    (hc : ∀ q : Fin 68, ∃ p ∈ S, hit q p = true) : False := by
  classical
  have h : (∑ q : Fin 68, weights[q.val]!) ≤
      ∑ q : Fin 68, ∑ p ∈ S, if hit q p then weights[q.val]! else 0 := by
    apply Finset.sum_le_sum
    intro q _
    obtain ⟨p, hp, hh⟩ := hc q
    have hsingle : (if hit q p then weights[q.val]! else 0) ≤
        ∑ p' ∈ S, if hit q p' then weights[q.val]! else 0 :=
      Finset.single_le_sum (f := fun p' => if hit q p' then weights[q.val]! else 0)
        (fun _ _ => Nat.zero_le _) hp
    simpa [hh] using hsingle
  rw [Finset.sum_comm] at h
  have hload : (∑ p ∈ S, ∑ q : Fin 68, if hit q p then weights[q.val]! else 0) ≤
      S.card * 17 := by
    calc
      _ ≤ ∑ _p ∈ S, (17 : Nat) := Finset.sum_le_sum (fun p _ => load_bound p)
      _ = _ := by simp
  rw [weight_total] at h
  omega

end FleetHelpers.FiveCoverPGTwelveLinkDual
