module
public import GapRectangle98
@[expose] public section
namespace A154258.ParityGapData
open GapRectangle98

def distance (p : Nat) : Nat := if p=0 then 48 else 46
private def modulus (p : Nat) : Nat := if p=0 then 1023 else 1131
private def mask (p : Nat) : Nat := if p=0 then 395012446130092404520009537274143692374061490942293853350476292004939339922912020976975221536452148621827291330554173725998535847365238765368195600972745746110290449924079934616345503050696594078323618189690416301560525991142880735986054590132865773888973636277381062914746811926693503055506309652043291732 else 7520416922364874921213300812725570212655643811959674130244846970095279711238422805328448706128417060387736709728549009472564475392407241223857627152251280394446472810100210511583886345127198762678439984728282529225672367646801262223643343630343250137922284940364385756510498171400249649501322134991183708605403566640092930717052727493532410
private def marked (p x : Nat) : Bool := (mask p).testBit (x%modulus p)
private instance (s t : Nat) : Decidable (eligible s t) := by unfold eligible; infer_instance
private def inspect (p s t : Nat) : Bool :=
  if eligible s t ∧ value s t%2=p then
    marked p (value s t) && !(marked p (value s t+distance p))
  else true

private def through (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => through f n && f (n+1)
private theorem lookup (f : Nat → Bool) (n k : Nat) (hk : k≤n)
    (h : through f n=true) : f k=true := by
  induction n with
  | zero =>
    have e : k=0 := by omega
    exact e ▸ h
  | succ n ih =>
    have split := Bool.and_eq_true_iff.mp h
    by_cases e : k=n+1
    · exact e ▸ split.2
    · exact ih (by omega) split.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked : through (fun p => through (fun s => through (inspect p s) 13) 26) 1=true := by decide

private theorem colors {p s t : Nat} (hp : p≤1) (hs : s≤26) (ht : t≤13)
    (he : eligible s t) (hc : value s t%2=p) :
    marked p (value s t)=true ∧ marked p (value s t+distance p)=false := by
  have cert := lookup (inspect p s) 13 t ht
    (lookup (fun i => through (inspect p i) 13) 26 s hs
      (lookup (fun k => through (fun i => through (inspect k i) 13) 26) 1 p hp checked))
  unfold inspect at cert
  rw [if_pos (And.intro he hc)] at cert
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cert
  refine ⟨a,?_⟩
  cases e : marked p (value s t+distance p) with
  | false => rfl
  | true => simp [e] at b

theorem separates {p s t b u : Nat} (hp : p≤1) (hs : s≤26) (ht : t≤13)
    (hb : b≤26) (hu : u≤13) (ha : eligible s t) (hz : eligible b u)
    (h1 : value s t%2=p) (h2 : value b u%2=p) : value s t+distance p≠value b u := by
  intro eq
  have l := (colors hp hs ht ha h1).2
  have r := (colors hp hb hu hz h2).1
  rw [eq,r] at l
  contradiction

private def witness0 : List (Nat × Nat × Nat × Nat) := [
  (2,2,3,2),(2,2,4,2),(2,2,2,3),(2,2,5,2),(2,2,4,3),
  (4,2,2,4),(2,2,5,3),(2,2,2,4),(2,2,3,4),(2,2,4,4),
  (5,2,6,4),(2,2,5,4),(4,2,6,4),(4,4,2,5),(2,2,6,4),
  (2,4,2,5),(2,4,3,5),(2,4,4,5),(5,2,8,3),(2,2,7,4),
  (4,2,8,3),(4,2,2,5),(2,2,8,3),(2,2,2,5),(2,2,3,5),
  (2,2,4,5),(5,2,6,5),(2,2,5,5),(4,2,6,5),(2,5,10,2),
  (2,2,6,5),(5,2,7,5),(2,2,9,2),(4,2,7,5),(5,5,2,6),
  (2,2,7,5),(4,5,2,6),(2,5,10,4),(2,5,2,6),(5,2,8,5),
  (2,2,9,4),(4,2,8,5),(2,5,5,6),(2,2,8,5),(5,4,9,5),
  (2,4,10,2),(4,4,9,5)]
private def witness1 : List (Nat × Nat × Nat × Nat) := [
  (2,3,5,2),(2,3,4,3),(3,2,5,2),(2,3,5,3),(2,3,2,4),
  (2,3,3,4),(2,3,4,4),(3,2,3,4),(2,3,5,4),(4,3,6,4),
  (3,2,5,4),(2,3,6,4),(4,6,10,5),(3,2,6,4),(2,6,10,5),
  (3,4,3,5),(2,3,7,4),(4,3,8,3),(3,2,7,4),(2,3,8,3),
  (2,3,2,5),(2,3,3,5),(2,3,4,5),(3,2,3,5),(2,3,5,5),
  (4,3,6,5),(3,2,5,5),(2,3,6,5),(3,5,10,2),(2,3,9,2),
  (4,3,7,5),(3,2,9,2),(2,3,7,5),(5,3,9,4),(3,2,7,5),
  (4,3,9,4),(3,5,10,4),(2,3,9,4),(4,3,8,5),(3,2,9,4),
  (2,3,8,5),(3,5,5,6),(3,2,8,5),(6,5,7,6),(3,4,10,2)]

private def chosen (p d : Nat) : Nat × Nat × Nat × Nat :=
  ((if p=0 then witness0 else witness1)[d-1]?).getD (0,0,0,0)
def Witness (p d s t b u : Nat) : Prop :=
  eligible s t ∧ eligible b u ∧ value s t%2=p ∧ value s t+d=value b u
private instance (p d s t b u : Nat) : Decidable (Witness p d s t b u) := by
  unfold Witness
  infer_instance
private def test (p d : Nat) : Bool :=
  let w := chosen p d
  if 0<d ∧ d<distance p then decide (Witness p d w.1 w.2.1 w.2.2.1 w.2.2.2) else true

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem all_short : through (fun p => through (test p) 47) 1=true := by decide

theorem shorter {p d : Nat} (hp : p≤1) (hd : 0<d) (hlt : d<distance p) :
    ∃ s t b u, Witness p d s t b u := by
  have bound : distance p≤48 := by unfold distance; split <;> decide
  have h := lookup (test p) 47 d (by omega)
    (lookup (fun k => through (test k) 47) 1 p hp all_short)
  unfold test at h
  rw [if_pos (And.intro hd hlt)] at h
  let w := chosen p d
  exact ⟨w.1,w.2.1,w.2.2.1,w.2.2.2,of_decide_eq_true h⟩

#print axioms separates
#print axioms shorter
end A154258.ParityGapData
