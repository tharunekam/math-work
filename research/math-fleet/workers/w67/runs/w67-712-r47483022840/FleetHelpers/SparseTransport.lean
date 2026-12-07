prelude
import FleetHelpers.MarkedLinkTransport

namespace FleetHelpers.SparseTransport
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedRelabelling
open FleetHelpers.RootRestriction
open FleetHelpers.MarkedLinkTransport

structure Domain where
  pairs : List Nat
  triples : List Nat
  sidesAt : Nat → List Nat

def geometryFor (n : Nat) (d : Domain) : Bool :=
  (d.pairs == FleetHelpers.MarkedCore.masks n 2) && (d.triples == FleetHelpers.MarkedCore.masks n 3) &&
    every (fun t => d.sidesAt t == sides n t) d.triples

def quick (d : Domain) (rho : List Nat) : Bool :=
  let source := d.pairs
  let action := moved rho
  let back := moved (inverse rho)
  let imgs := source.map action
  every (fun p => imgs.contains p) source &&
    every (fun p => source.contains (action p) && (back (action p)==p)) source &&
    (back 3==3) &&
    every (fun t => let u := action t
      every (fun p => let v := action p; (u &&& v)==v) (d.sidesAt t)) d.triples

private theorem fromMembers {α : Type} (f : α → Bool) (xs : List α) (h : ∀ x∈xs, f x=true) :
    every f xs=true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [every,hx,tail]

theorem sound {n : Nat} {d : Domain} {rho : List Nat} (domain : geometryFor n d=true)
    (check : quick d rho=true) : validateTransport n rho=true := by
  have geo : d.pairs=FleetHelpers.MarkedCore.masks n 2 ∧ d.triples=FleetHelpers.MarkedCore.masks n 3 ∧
      every (fun t => d.sidesAt t == sides n t) d.triples=true := by
    simpa [geometryFor,and_assoc] using domain
  have data : every (fun p => (d.pairs.map (moved rho)).contains p) d.pairs=true ∧
      every (fun p => d.pairs.contains (moved rho p) && (moved (inverse rho) (moved rho p)==p)) d.pairs=true ∧
      moved (inverse rho) 3=3 ∧ every (fun t => every (fun p => (moved rho t &&& moved rho p)==moved rho p)
        (d.sidesAt t)) d.triples=true := by
    simpa [quick,and_assoc] using check
  obtain ⟨cover,pairData,mark,incident⟩ := data
  unfold validateTransport
  simp only [Bool.and_eq_true,and_assoc,beq_iff_eq]
  refine ⟨by simpa [geo.1] using cover,?_,mark,?_⟩
  · apply fromMembers
    intro p hp
    have h := everyMem pairData (geo.1.symm ▸ hp)
    have a : moved rho p∈d.pairs ∧ moved (inverse rho) (moved rho p)=p := by simpa using h
    simpa using a.2
  · apply fromMembers
    intro t ht
    have mem : t∈d.triples := geo.2.1.symm ▸ ht
    have cards : d.sidesAt t=sides n t := by simpa using everyMem geo.2.2 mem
    have inner := everyMem incident mem
    apply fromMembers
    intro p hp
    have contained : (moved rho t &&& moved rho p)=moved rho p := by
      simpa using everyMem inner (cards.symm ▸ hp)
    have allPair : p∈d.pairs := geo.1.symm ▸ (List.mem_filter.mp hp).1
    have h : moved rho p∈d.pairs ∧ moved (inverse rho) (moved rho p)=p := by
      simpa using everyMem pairData allPair
    have present : moved rho p∈sides n (moved rho t) := by
      apply List.mem_filter.mpr
      exact ⟨geo.1 ▸ h.1,by simpa using contained⟩
    simpa using present

def faces8 : Nat → List Nat
  | 7 => [3,5,6]
  | 11 => [3,9,10]
  | 13 => [5,9,12]
  | 14 => [6,10,12]
  | 19 => [3,17,18]
  | 21 => [5,17,20]
  | 22 => [6,18,20]
  | 25 => [9,17,24]
  | 26 => [10,18,24]
  | 28 => [12,20,24]
  | 35 => [3,33,34]
  | 37 => [5,33,36]
  | 38 => [6,34,36]
  | 41 => [9,33,40]
  | 42 => [10,34,40]
  | 44 => [12,36,40]
  | 49 => [17,33,48]
  | 50 => [18,34,48]
  | 52 => [20,36,48]
  | 56 => [24,40,48]
  | 67 => [3,65,66]
  | 69 => [5,65,68]
  | 70 => [6,66,68]
  | 73 => [9,65,72]
  | 74 => [10,66,72]
  | 76 => [12,68,72]
  | 81 => [17,65,80]
  | 82 => [18,66,80]
  | 84 => [20,68,80]
  | 88 => [24,72,80]
  | 97 => [33,65,96]
  | 98 => [34,66,96]
  | 100 => [36,68,96]
  | 104 => [40,72,96]
  | 112 => [48,80,96]
  | 131 => [3,129,130]
  | 133 => [5,129,132]
  | 134 => [6,130,132]
  | 137 => [9,129,136]
  | 138 => [10,130,136]
  | 140 => [12,132,136]
  | 145 => [17,129,144]
  | 146 => [18,130,144]
  | 148 => [20,132,144]
  | 152 => [24,136,144]
  | 161 => [33,129,160]
  | 162 => [34,130,160]
  | 164 => [36,132,160]
  | 168 => [40,136,160]
  | 176 => [48,144,160]
  | 193 => [65,129,192]
  | 194 => [66,130,192]
  | 196 => [68,132,192]
  | 200 => [72,136,192]
  | 208 => [80,144,192]
  | 224 => [96,160,192]
  | _ => []

def domain8 : Domain := ⟨[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192], [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224],faces8⟩

set_option maxHeartbeats 30000000 in
theorem geometry8 : geometryFor 8 domain8=true := by decide +kernel

def faces9 : Nat → List Nat
  | 7 => [3,5,6]
  | 11 => [3,9,10]
  | 13 => [5,9,12]
  | 14 => [6,10,12]
  | 19 => [3,17,18]
  | 21 => [5,17,20]
  | 22 => [6,18,20]
  | 25 => [9,17,24]
  | 26 => [10,18,24]
  | 28 => [12,20,24]
  | 35 => [3,33,34]
  | 37 => [5,33,36]
  | 38 => [6,34,36]
  | 41 => [9,33,40]
  | 42 => [10,34,40]
  | 44 => [12,36,40]
  | 49 => [17,33,48]
  | 50 => [18,34,48]
  | 52 => [20,36,48]
  | 56 => [24,40,48]
  | 67 => [3,65,66]
  | 69 => [5,65,68]
  | 70 => [6,66,68]
  | 73 => [9,65,72]
  | 74 => [10,66,72]
  | 76 => [12,68,72]
  | 81 => [17,65,80]
  | 82 => [18,66,80]
  | 84 => [20,68,80]
  | 88 => [24,72,80]
  | 97 => [33,65,96]
  | 98 => [34,66,96]
  | 100 => [36,68,96]
  | 104 => [40,72,96]
  | 112 => [48,80,96]
  | 131 => [3,129,130]
  | 133 => [5,129,132]
  | 134 => [6,130,132]
  | 137 => [9,129,136]
  | 138 => [10,130,136]
  | 140 => [12,132,136]
  | 145 => [17,129,144]
  | 146 => [18,130,144]
  | 148 => [20,132,144]
  | 152 => [24,136,144]
  | 161 => [33,129,160]
  | 162 => [34,130,160]
  | 164 => [36,132,160]
  | 168 => [40,136,160]
  | 176 => [48,144,160]
  | 193 => [65,129,192]
  | 194 => [66,130,192]
  | 196 => [68,132,192]
  | 200 => [72,136,192]
  | 208 => [80,144,192]
  | 224 => [96,160,192]
  | 259 => [3,257,258]
  | 261 => [5,257,260]
  | 262 => [6,258,260]
  | 265 => [9,257,264]
  | 266 => [10,258,264]
  | 268 => [12,260,264]
  | 273 => [17,257,272]
  | 274 => [18,258,272]
  | 276 => [20,260,272]
  | 280 => [24,264,272]
  | 289 => [33,257,288]
  | 290 => [34,258,288]
  | 292 => [36,260,288]
  | 296 => [40,264,288]
  | 304 => [48,272,288]
  | 321 => [65,257,320]
  | 322 => [66,258,320]
  | 324 => [68,260,320]
  | 328 => [72,264,320]
  | 336 => [80,272,320]
  | 352 => [96,288,320]
  | 385 => [129,257,384]
  | 386 => [130,258,384]
  | 388 => [132,260,384]
  | 392 => [136,264,384]
  | 400 => [144,272,384]
  | 416 => [160,288,384]
  | 448 => [192,320,384]
  | _ => []

def domain9 : Domain := ⟨[3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384], [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448],faces9⟩

set_option maxHeartbeats 30000000 in
theorem geometry9 : geometryFor 9 domain9=true := by decide +kernel

#print axioms sound
#print axioms geometry8
#print axioms geometry9
end FleetHelpers.SparseTransport
