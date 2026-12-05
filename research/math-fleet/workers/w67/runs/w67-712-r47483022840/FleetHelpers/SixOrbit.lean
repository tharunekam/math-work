import FleetHelpers.SixVertexSets

namespace FleetHelpers.SixOrbit

open FleetHelpers.SixVertex

/-- Labeled images of the representative with present-edge mask 261091.
Positions are the lexicographic triples of 0,...,5, lowest bit first. -/
def witnesses : List (Nat × List Nat) := [
  (261091, [0, 1, 2, 3, 4, 5]),
  (391125, [0, 1, 2, 4, 3, 5]),
  (454585, [0, 1, 2, 5, 3, 4]),
  (490397, [0, 2, 1, 3, 4, 5]),
  (505771, [0, 2, 1, 4, 3, 5]),
  (511943, [0, 2, 1, 5, 3, 4]),
  (517613, [0, 3, 4, 5, 1, 2]),
  (518875, [0, 4, 3, 5, 1, 2]),
  (521015, [0, 5, 3, 4, 1, 2]),
  (647030, [0, 1, 3, 4, 2, 5]),
  (704250, [0, 1, 3, 5, 2, 4]),
  (752254, [0, 3, 1, 2, 4, 5]),
  (761326, [0, 2, 4, 5, 1, 3]),
  (767847, [0, 3, 1, 5, 2, 4]),
  (768827, [0, 4, 2, 5, 1, 3]),
  (773867, [0, 3, 1, 4, 2, 5]),
  (776919, [0, 5, 2, 4, 1, 3]),
  (818684, [0, 1, 4, 5, 2, 3]),
  (876254, [0, 2, 3, 5, 1, 4]),
  (882493, [0, 3, 2, 5, 1, 4]),
  (883543, [0, 4, 1, 5, 2, 3]),
  (898430, [0, 4, 1, 2, 3, 5]),
  (904669, [0, 4, 1, 3, 2, 5]),
  (906727, [0, 5, 2, 3, 1, 4]),
  (933694, [0, 2, 3, 4, 1, 5]),
  (945885, [0, 3, 2, 4, 1, 5]),
  (948923, [0, 5, 1, 4, 2, 3]),
  (962027, [0, 4, 2, 3, 1, 5]),
  (964029, [0, 5, 1, 3, 2, 4]),
  (969982, [0, 5, 1, 2, 3, 4])
]

def orbitMasks := witnesses.map Prod.fst

def Permutation6 (p : List Nat) : Prop :=
  p.length = 6 ∧ p.Nodup ∧ ∀ x ∈ p, x < 6

def relabel (present : Nat) (p : List Nat) : Nat :=
  triples.zipIdx.foldl (fun out target =>
    if triples.zipIdx.any (fun source =>
      present.testBit source.2 && source.1.all (fun x =>
        target.1.contains ((p[x]?).getD 6))) then
      out ||| (1 <<< target.2)
    else out) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem permutation_witnesses :
    ∀ t ∈ witnesses, Permutation6 t.2 ∧ relabel 261091 t.2 = t.1 := by
  unfold Permutation6
  decide +kernel

/-- First component gives four-set coverage, second the individual triple bit. -/
def candidates : List (Nat × Nat) :=
  masks.zipIdx.map fun item => (item.1, 1 <<< item.2)

def classify : List (Nat × Nat) → Nat → Nat → Nat → Bool
  | [], b, covered, removed =>
    if b == 0 && covered == 32767 then orbitMasks.contains (1048575 ^^^ removed) else true
  | x :: xs, b, covered, removed =>
    classify xs b covered removed &&
      match b with
      | 0 => true
      | t+1 => classify xs t (covered ||| x.1) (removed ||| x.2)

private theorem classify_sound {chosen available : List (Nat × Nat)}
    (hs : chosen.Sublist available) (covered removed : Nat)
    (hpass : classify available chosen.length covered removed = true)
    (hall : chosen.foldl (fun c (p : Nat × Nat) => c ||| p.1) covered = 32767) :
    orbitMasks.contains (1048575 ^^^ chosen.foldl (fun m (p : Nat × Nat) => m ||| p.2) removed) = true := by
  induction hs generalizing covered removed with
  | slnil =>
    simp only [List.foldl_nil] at hall ⊢
    simpa [classify, hall] using hpass
  | cons x h ih =>
    exact ih covered removed (Bool.and_eq_true_iff.mp hpass).1 hall
  | cons_cons x h ih =>
    exact ih (covered ||| x.1) (removed ||| x.2) (Bool.and_eq_true_iff.mp hpass).2 hall

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exhaustive_classification : classify candidates 6 0 0 = true := by decide +kernel

/-- Every six-omission cover has a complement obtained by relabeling the same
representative. Each relabeling is certified to permute all six vertices. -/
theorem every_six_cover_in_one_orbit {chosen : List (Nat × Nat)}
    (hsub : chosen.Sublist candidates) (hsize : chosen.length = 6)
    (hall : chosen.foldl (fun c (p : Nat × Nat) => c ||| p.1) 0 = 32767) :
    ∃ p, Permutation6 p ∧ relabel 261091 p =
      1048575 ^^^ chosen.foldl (fun m (a : Nat × Nat) => m ||| a.2) 0 := by
  have hm := classify_sound hsub 0 0 (hsize.symm ▸ exhaustive_classification) hall
  have hmem : (1048575 ^^^ chosen.foldl (fun m (a : Nat × Nat) => m ||| a.2) 0) ∈
      witnesses.map Prod.fst := by simpa [orbitMasks] using hm
  obtain ⟨t, ht, heq⟩ := List.mem_map.mp hmem
  exact ⟨t.2, (permutation_witnesses t ht).1, (permutation_witnesses t ht).2.trans heq⟩

/-- Exact present mask of every six-omission cover belongs to the thirty labeled cases. -/
theorem mask_mem_of_cover {chosen : List (Nat × Nat)} (hsub : chosen.Sublist candidates)
    (hsize : chosen.length = 6)
    (hall : chosen.foldl (fun c (p : Nat × Nat) => c ||| p.1) 0 = 32767) :
    (1048575 ^^^ chosen.foldl (fun m (p : Nat × Nat) => m ||| p.2) 0) ∈ orbitMasks := by
  simpa using classify_sound hsub 0 0 (hsize.symm ▸ exhaustive_classification) hall

end FleetHelpers.SixOrbit
