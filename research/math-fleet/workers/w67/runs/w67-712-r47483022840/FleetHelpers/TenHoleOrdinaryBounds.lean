prelude
import FleetHelpers.TenHoleHereditaryBounds

namespace FleetHelpers.TenHoleIncidence
open WordSampling IntegerBoxCertificate TenHoleSubsetBounds

inductive Kind where
  | subset | all | vertex | pair
  deriving DecidableEq

structure Row where
  kind : Kind
  mask : Nat
  multiplier : Nat

def columns (holes : List Nat) : List Nat :=
  triples13.filter fun t => !holes.contains t

def incident (holes : List Nat) (mask : Nat) : Nat :=
  (holes.filter fun t => inside t mask).length

def vertexLimit (holes : List Nat) (mask : Nat) : Int :=
  37 + (card (mask &&& 3) : Int) + (incident holes mask : Int)

def pairLimit (holes : List Nat) (mask : Nat) : Int :=
  let special := card (mask &&& 3)
  (incident holes mask : Int) + (if special=2 then -1 else 6 + (special : Int))

def within (holes : List Nat) (u : Nat) (v : Nat → Int) : Int :=
  total ((columns holes).filter (inside u)) v

def through (holes : List Nat) (u : Nat) (v : Nat → Int) : Int :=
  total ((columns holes).filter fun t => inside t u) v

/-- Natural necessary inequalities on the ordinary triples of a marked orbit. -/
structure OrdinaryBounds (holes : List Nat) (v : Nat → Int) : Prop where
  box : ∀ t, 0 ≤ v t ∧ v t ≤ 1
  edges : 171 ≤ total (columns holes) v
  induced : ∀ u, u < 8192 → within holes u v ≤ (ordinaryCap (card u) (holesIn holes u) : Int)
  degree : ∀ u, u < 8192 → card u = 1 → through holes u v ≤ vertexLimit holes u
  codegree : ∀ u, u < 8192 → card u = 2 → pairLimit holes u ≤ through holes u v

def positive (r : Row) : Bool :=
  match r.kind with | .subset | .vertex => true | .all | .pair => false

def accept (r : Row) : Nat → Bool :=
  match r.kind with
  | .subset => inside r.mask
  | .all => fun _ => true
  | .vertex | .pair => fun t => inside t r.mask

def coeff (r : Row) (t : Nat) : Int := if accept r t then (if positive r then 1 else -1) else 0

def bound (holes : List Nat) (r : Row) : Int :=
  match r.kind with
  | .subset => ordinaryCap (card r.mask) (holesIn holes r.mask)
  | .all => -171
  | .vertex => vertexLimit holes r.mask
  | .pair => -(pairLimit holes r.mask)

def admissible (r : Row) : Bool :=
  match r.kind with
  | .subset | .all => decide (r.mask < 8192)
  | .vertex => decide (r.mask < 8192 ∧ card r.mask = 1)
  | .pair => decide (r.mask < 8192 ∧ card r.mask = 2)

def mass (r : Row) : Int := (r.multiplier : Int)

def strict (rows : List Row) (holes : List Nat) : Prop :=
  total rows (fun r => mass r * bound holes r) <
    total (columns holes) (fun t => negativePart (total rows (fun r => mass r * coeff r t)))

instance (rows : List Row) (holes : List Nat) : Decidable (strict rows holes) :=
  inferInstanceAs (Decidable (_ < (_ : Int)))

theorem selectedSum (ts : List Nat) (r : Row) (v : Nat → Int) :
    total ts (fun t => coeff r t * v t) =
      if positive r then total (ts.filter (accept r)) v else -(total (ts.filter (accept r)) v) := by
  induction ts with
  | nil => cases positive r <;> simp [total]
  | cons t ts ih =>
    change coeff r t * v t + total ts (fun t => coeff r t * v t) = _
    rw [ih]
    cases h : positive r <;> cases ht : accept r t <;> simp [coeff, h, ht, total] <;> omega

private theorem filterAll (ts : List Nat) : ts.filter (fun _ => true) = ts := by
  induction ts with
  | nil => rfl
  | cons t tail ih => simp [ih]

theorem rowSound (r : Row) (holes : List Nat) (v : Nat → Int)
    (ok : admissible r = true) (h : OrdinaryBounds holes v) :
    total (columns holes) (fun t => coeff r t * v t) ≤ bound holes r := by
  rcases r with ⟨kind,u,m⟩
  rw [selectedSum]
  cases kind with
  | subset =>
    have good : u < 8192 := of_decide_eq_true ok
    simpa [positive, accept, bound, within] using h.induced u good
  | all =>
    have e := h.edges
    simpa [positive, accept, bound, filterAll] using (Int.neg_le_neg e)
  | vertex =>
    have good : u < 8192 ∧ card u = 1 := of_decide_eq_true ok
    simpa [positive, accept, bound, through] using h.degree u good.1 good.2
  | pair =>
    have good : u < 8192 ∧ card u = 2 := of_decide_eq_true ok
    simpa [positive, accept, bound, through] using Int.neg_le_neg (h.codegree u good.1 good.2)

theorem excludes (rows : List Row) (holes : List Nat)
    (ok : rows.all admissible = true) (sep : strict rows holes)
    (v : Nat → Int) (h : OrdinaryBounds holes v) : False := by
  apply IntegerBoxCertificate.excludes rows (columns holes) coeff mass (bound holes) sep
    (fun r _ => Int.natCast_nonneg r.multiplier) 1 (by decide) v
  · intro t _; exact h.box t
  · intro r hr
    simpa only [Int.one_mul] using rowSound r holes v (List.all_eq_true.mp ok r hr) h

end FleetHelpers.TenHoleIncidence

namespace FleetHelpers.TenHoleOrbit1
open TenHoleIncidence

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def incidenceRows : List TenHoleIncidence.Row := [
  ⟨.subset, 8166, 4⟩,
  ⟨.all, 8191, 64⟩,
  ⟨.vertex, 1, 60⟩,
  ⟨.vertex, 8, 23⟩,
  ⟨.vertex, 16, 27⟩,
  ⟨.pair, 9, 20⟩,
  ⟨.pair, 17, 24⟩,
  ⟨.pair, 24, 6⟩,
  ⟨.subset, 8150, 5⟩,
  ⟨.vertex, 32, 27⟩,
  ⟨.pair, 33, 24⟩,
  ⟨.pair, 40, 7⟩,
  ⟨.subset, 8142, 6⟩,
  ⟨.pair, 48, 8⟩,
  ⟨.subset, 57, 1⟩,
  ⟨.subset, 8118, 4⟩,
  ⟨.vertex, 64, 23⟩,
  ⟨.pair, 65, 20⟩,
  ⟨.pair, 72, 6⟩,
  ⟨.subset, 8110, 5⟩,
  ⟨.pair, 80, 7⟩,
  ⟨.subset, 89, 1⟩,
  ⟨.subset, 8094, 4⟩,
  ⟨.pair, 96, 6⟩,
  ⟨.subset, 105, 1⟩,
  ⟨.subset, 113, 1⟩,
  ⟨.subset, 7670, 2⟩,
  ⟨.vertex, 512, 7⟩,
  ⟨.pair, 513, 6⟩,
  ⟨.pair, 520, 3⟩,
  ⟨.subset, 7662, 2⟩,
  ⟨.pair, 528, 3⟩,
  ⟨.subset, 537, 1⟩,
  ⟨.subset, 7614, 2⟩,
  ⟨.pair, 576, 3⟩,
  ⟨.subset, 585, 1⟩,
  ⟨.subset, 593, 1⟩,
  ⟨.subset, 7158, 3⟩,
  ⟨.vertex, 1024, 13⟩,
  ⟨.pair, 1025, 10⟩,
  ⟨.pair, 1032, 5⟩,
  ⟨.subset, 7150, 3⟩,
  ⟨.pair, 1040, 5⟩,
  ⟨.subset, 1049, 1⟩,
  ⟨.subset, 7134, 4⟩,
  ⟨.pair, 1056, 7⟩,
  ⟨.subset, 1065, 2⟩,
  ⟨.subset, 1073, 2⟩,
  ⟨.subset, 6134, 2⟩,
  ⟨.vertex, 2048, 7⟩,
  ⟨.pair, 2049, 6⟩,
  ⟨.pair, 2056, 3⟩,
  ⟨.subset, 6110, 2⟩,
  ⟨.pair, 2080, 3⟩,
  ⟨.subset, 2089, 1⟩,
  ⟨.subset, 6078, 2⟩,
  ⟨.pair, 2112, 3⟩,
  ⟨.subset, 2121, 1⟩,
  ⟨.subset, 2145, 1⟩,
  ⟨.subset, 5015, 1⟩,
  ⟨.pair, 1088, 2⟩,
  ⟨.pair, 3072, 1⟩,
  ⟨.subset, 4078, 4⟩,
  ⟨.vertex, 4096, 13⟩,
  ⟨.pair, 4097, 10⟩,
  ⟨.pair, 4112, 7⟩,
  ⟨.subset, 4062, 3⟩,
  ⟨.pair, 4128, 5⟩,
  ⟨.subset, 4145, 2⟩,
  ⟨.subset, 4030, 3⟩,
  ⟨.pair, 4160, 5⟩,
  ⟨.subset, 4177, 2⟩,
  ⟨.subset, 4193, 1⟩,
  ⟨.subset, 3495, 1⟩,
  ⟨.pair, 4104, 2⟩,
  ⟨.pair, 4608, 1⟩,
  ⟨.subset, 3015, 1⟩,
  ⟨.pair, 5120, 2⟩,
  ⟨.subset, 5192, 1⟩,
  ⟨.subset, 2959, 1⟩]

theorem validIncidenceRows : incidenceRows.all admissible = true := by decide
theorem strictIncidence : strict incidenceRows holes := by decide
theorem excludedByOrdinaryCounts (v : Nat → Int) (h : OrdinaryBounds holes v) : False :=
  TenHoleIncidence.excludes incidenceRows holes validIncidenceRows strictIncidence v h

end FleetHelpers.TenHoleOrbit1

namespace FleetHelpers.TenHoleOrbit2
open TenHoleIncidence

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def incidenceRows : List TenHoleIncidence.Row := [
  ⟨.subset, 8166, 5⟩,
  ⟨.all, 8191, 65⟩,
  ⟨.vertex, 1, 63⟩,
  ⟨.vertex, 8, 34⟩,
  ⟨.vertex, 16, 20⟩,
  ⟨.pair, 9, 32⟩,
  ⟨.pair, 17, 18⟩,
  ⟨.pair, 24, 7⟩,
  ⟨.subset, 8150, 10⟩,
  ⟨.vertex, 32, 33⟩,
  ⟨.pair, 33, 31⟩,
  ⟨.pair, 40, 14⟩,
  ⟨.subset, 8142, 5⟩,
  ⟨.pair, 48, 7⟩,
  ⟨.subset, 57, 2⟩,
  ⟨.subset, 8118, 4⟩,
  ⟨.vertex, 64, 15⟩,
  ⟨.pair, 65, 14⟩,
  ⟨.pair, 72, 5⟩,
  ⟨.subset, 8110, 3⟩,
  ⟨.pair, 80, 4⟩,
  ⟨.subset, 89, 1⟩,
  ⟨.subset, 8094, 3⟩,
  ⟨.pair, 96, 4⟩,
  ⟨.subset, 105, 1⟩,
  ⟨.subset, 113, 1⟩,
  ⟨.subset, 7670, 2⟩,
  ⟨.vertex, 512, 7⟩,
  ⟨.pair, 513, 6⟩,
  ⟨.pair, 520, 3⟩,
  ⟨.subset, 7662, 2⟩,
  ⟨.pair, 528, 3⟩,
  ⟨.subset, 537, 1⟩,
  ⟨.subset, 7614, 2⟩,
  ⟨.pair, 576, 3⟩,
  ⟨.subset, 585, 1⟩,
  ⟨.subset, 593, 1⟩,
  ⟨.subset, 7158, 4⟩,
  ⟨.vertex, 1024, 15⟩,
  ⟨.pair, 1025, 14⟩,
  ⟨.pair, 1032, 7⟩,
  ⟨.subset, 7150, 3⟩,
  ⟨.pair, 1040, 4⟩,
  ⟨.subset, 1049, 1⟩,
  ⟨.subset, 7134, 5⟩,
  ⟨.pair, 1056, 8⟩,
  ⟨.subset, 1065, 3⟩,
  ⟨.subset, 1073, 1⟩,
  ⟨.subset, 6134, 5⟩,
  ⟨.vertex, 2048, 17⟩,
  ⟨.pair, 2049, 15⟩,
  ⟨.pair, 2056, 9⟩,
  ⟨.subset, 6110, 6⟩,
  ⟨.pair, 2080, 10⟩,
  ⟨.subset, 2089, 4⟩,
  ⟨.subset, 6078, 2⟩,
  ⟨.pair, 2112, 3⟩,
  ⟨.subset, 2121, 1⟩,
  ⟨.subset, 2145, 1⟩,
  ⟨.subset, 5511, 1⟩,
  ⟨.pair, 544, 1⟩,
  ⟨.pair, 2064, 2⟩,
  ⟨.pair, 2560, 1⟩,
  ⟨.subset, 5078, 2⟩,
  ⟨.pair, 3072, 3⟩,
  ⟨.subset, 3121, 1⟩,
  ⟨.subset, 5063, 1⟩]

theorem validIncidenceRows : incidenceRows.all admissible = true := by decide
theorem strictIncidence : strict incidenceRows holes := by decide
theorem excludedByOrdinaryCounts (v : Nat → Int) (h : OrdinaryBounds holes v) : False :=
  TenHoleIncidence.excludes incidenceRows holes validIncidenceRows strictIncidence v h

end FleetHelpers.TenHoleOrbit2

namespace FleetHelpers.TenHoleOrbit3
open TenHoleIncidence

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def incidenceRows : List TenHoleIncidence.Row := [
  ⟨.subset, 8166, 54⟩,
  ⟨.all, 8191, 294⟩,
  ⟨.vertex, 1, 283⟩,
  ⟨.vertex, 8, 173⟩,
  ⟨.vertex, 16, 135⟩,
  ⟨.pair, 9, 162⟩,
  ⟨.pair, 17, 126⟩,
  ⟨.pair, 24, 75⟩,
  ⟨.subset, 8150, 4⟩,
  ⟨.vertex, 32, 38⟩,
  ⟨.pair, 33, 36⟩,
  ⟨.pair, 40, 6⟩,
  ⟨.subset, 8118, 13⟩,
  ⟨.vertex, 64, 63⟩,
  ⟨.pair, 65, 61⟩,
  ⟨.pair, 72, 19⟩,
  ⟨.subset, 8094, 14⟩,
  ⟨.pair, 96, 20⟩,
  ⟨.subset, 105, 2⟩,
  ⟨.subset, 8054, 24⟩,
  ⟨.vertex, 128, 69⟩,
  ⟨.pair, 129, 60⟩,
  ⟨.pair, 136, 45⟩,
  ⟨.subset, 8046, 24⟩,
  ⟨.pair, 144, 45⟩,
  ⟨.subset, 153, 21⟩,
  ⟨.subset, 7902, 6⟩,
  ⟨.vertex, 256, 22⟩,
  ⟨.pair, 257, 20⟩,
  ⟨.pair, 288, 12⟩,
  ⟨.subset, 7870, 7⟩,
  ⟨.pair, 320, 13⟩,
  ⟨.subset, 353, 6⟩,
  ⟨.subset, 7670, 24⟩,
  ⟨.vertex, 512, 71⟩,
  ⟨.pair, 513, 61⟩,
  ⟨.pair, 520, 44⟩,
  ⟨.subset, 7662, 18⟩,
  ⟨.pair, 528, 33⟩,
  ⟨.subset, 537, 15⟩,
  ⟨.subset, 7614, 6⟩,
  ⟨.pair, 576, 11⟩,
  ⟨.subset, 585, 5⟩,
  ⟨.subset, 7526, 6⟩,
  ⟨.pair, 640, 15⟩,
  ⟨.subset, 7158, 18⟩,
  ⟨.vertex, 1024, 54⟩,
  ⟨.pair, 1025, 45⟩,
  ⟨.pair, 1032, 33⟩,
  ⟨.subset, 7150, 18⟩,
  ⟨.pair, 1040, 33⟩,
  ⟨.subset, 1049, 15⟩,
  ⟨.subset, 7014, 6⟩,
  ⟨.pair, 1152, 15⟩,
  ⟨.subset, 6503, 9⟩,
  ⟨.pair, 1536, 12⟩,
  ⟨.subset, 1689, 3⟩,
  ⟨.subset, 6398, 3⟩,
  ⟨.pair, 768, 4⟩,
  ⟨.pair, 1280, 3⟩,
  ⟨.subset, 6134, 9⟩,
  ⟨.vertex, 2048, 40⟩,
  ⟨.pair, 2049, 38⟩,
  ⟨.pair, 2056, 15⟩,
  ⟨.subset, 6110, 8⟩,
  ⟨.pair, 2080, 14⟩,
  ⟨.subset, 2089, 2⟩,
  ⟨.subset, 6078, 13⟩,
  ⟨.pair, 2112, 23⟩,
  ⟨.subset, 2121, 6⟩,
  ⟨.subset, 2145, 6⟩,
  ⟨.subset, 5790, 4⟩,
  ⟨.pair, 2304, 6⟩,
  ⟨.subset, 5783, 1⟩,
  ⟨.pair, 264, 2⟩,
  ⟨.subset, 5558, 4⟩,
  ⟨.pair, 2560, 5⟩,
  ⟨.subset, 2817, 1⟩,
  ⟨.subset, 2825, 1⟩,
  ⟨.subset, 2881, 1⟩,
  ⟨.subset, 5271, 1⟩,
  ⟨.pair, 544, 1⟩]

theorem validIncidenceRows : incidenceRows.all admissible = true := by decide
theorem strictIncidence : strict incidenceRows holes := by decide
theorem excludedByOrdinaryCounts (v : Nat → Int) (h : OrdinaryBounds holes v) : False :=
  TenHoleIncidence.excludes incidenceRows holes validIncidenceRows strictIncidence v h

end FleetHelpers.TenHoleOrbit3

namespace FleetHelpers.TenHoleOrbit4
open TenHoleIncidence

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def incidenceRows : List TenHoleIncidence.Row := [
  ⟨.subset, 8166, 23⟩,
  ⟨.all, 8191, 272⟩,
  ⟨.vertex, 1, 251⟩,
  ⟨.vertex, 8, 160⟩,
  ⟨.vertex, 16, 76⟩,
  ⟨.pair, 9, 146⟩,
  ⟨.pair, 17, 67⟩,
  ⟨.pair, 24, 34⟩,
  ⟨.subset, 8165, 1⟩,
  ⟨.vertex, 2, 13⟩,
  ⟨.pair, 10, 6⟩,
  ⟨.pair, 18, 4⟩,
  ⟨.subset, 8150, 41⟩,
  ⟨.vertex, 32, 129⟩,
  ⟨.pair, 33, 115⟩,
  ⟨.pair, 40, 57⟩,
  ⟨.subset, 8149, 1⟩,
  ⟨.pair, 34, 6⟩,
  ⟨.subset, 8142, 13⟩,
  ⟨.pair, 48, 19⟩,
  ⟨.subset, 8141, 1⟩,
  ⟨.subset, 57, 5⟩,
  ⟨.subset, 8118, 13⟩,
  ⟨.vertex, 64, 51⟩,
  ⟨.pair, 65, 42⟩,
  ⟨.pair, 72, 19⟩,
  ⟨.subset, 8117, 1⟩,
  ⟨.pair, 66, 4⟩,
  ⟨.subset, 8110, 5⟩,
  ⟨.pair, 80, 8⟩,
  ⟨.subset, 8109, 1⟩,
  ⟨.subset, 89, 2⟩,
  ⟨.subset, 8094, 13⟩,
  ⟨.pair, 96, 19⟩,
  ⟨.subset, 8093, 1⟩,
  ⟨.subset, 105, 5⟩,
  ⟨.subset, 113, 2⟩,
  ⟨.subset, 8054, 7⟩,
  ⟨.vertex, 128, 17⟩,
  ⟨.pair, 129, 17⟩,
  ⟨.pair, 136, 12⟩,
  ⟨.subset, 8046, 5⟩,
  ⟨.pair, 144, 10⟩,
  ⟨.subset, 153, 5⟩,
  ⟨.subset, 7670, 23⟩,
  ⟨.vertex, 512, 74⟩,
  ⟨.pair, 513, 62⟩,
  ⟨.pair, 520, 40⟩,
  ⟨.subset, 7669, 1⟩,
  ⟨.pair, 514, 4⟩,
  ⟨.subset, 7646, 21⟩,
  ⟨.pair, 544, 37⟩,
  ⟨.subset, 7645, 1⟩,
  ⟨.subset, 553, 15⟩,
  ⟨.subset, 7614, 11⟩,
  ⟨.pair, 576, 17⟩,
  ⟨.subset, 7613, 1⟩,
  ⟨.subset, 585, 5⟩,
  ⟨.subset, 609, 5⟩,
  ⟨.subset, 7158, 28⟩,
  ⟨.vertex, 1024, 88⟩,
  ⟨.pair, 1025, 76⟩,
  ⟨.pair, 1032, 49⟩,
  ⟨.subset, 7157, 1⟩,
  ⟨.pair, 1026, 4⟩,
  ⟨.subset, 7150, 16⟩,
  ⟨.pair, 1040, 27⟩,
  ⟨.subset, 7149, 1⟩,
  ⟨.subset, 1049, 10⟩,
  ⟨.subset, 7134, 21⟩,
  ⟨.pair, 1056, 37⟩,
  ⟨.subset, 7133, 1⟩,
  ⟨.subset, 1065, 15⟩,
  ⟨.subset, 1073, 5⟩,
  ⟨.subset, 7014, 4⟩,
  ⟨.pair, 1152, 5⟩,
  ⟨.subset, 6614, 6⟩,
  ⟨.pair, 1536, 16⟩,
  ⟨.subset, 6613, 1⟩,
  ⟨.subset, 6599, 3⟩,
  ⟨.pair, 528, 6⟩,
  ⟨.subset, 6551, 3⟩,
  ⟨.pair, 1088, 5⟩,
  ⟨.subset, 6535, 2⟩,
  ⟨.subset, 1659, 1⟩,
  ⟨.subset, 1673, 2⟩,
  ⟨.subset, 6502, 1⟩,
  ⟨.pair, 640, 1⟩]

theorem validIncidenceRows : incidenceRows.all admissible = true := by decide
theorem strictIncidence : strict incidenceRows holes := by decide
theorem excludedByOrdinaryCounts (v : Nat → Int) (h : OrdinaryBounds holes v) : False :=
  TenHoleIncidence.excludes incidenceRows holes validIncidenceRows strictIncidence v h

end FleetHelpers.TenHoleOrbit4
