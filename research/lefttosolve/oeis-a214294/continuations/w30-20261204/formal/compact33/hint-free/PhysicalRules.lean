import RegionalInputs
import Capsule
import PointCut
import WatchedControl

/-! Every decoded input is interpreted as a provable physical rule. An invalid
overlap, cut or tag yields a tautology. A bad token can therefore impede
verification but cannot strengthen the problem being proved. -/
namespace Packing33Pilot.P00.Capsule
open Std.Sat Rup

def tautology : Rup.Clause := [(0,false),(0,true)]
theorem tautology_true (v : Nat → Bool) : tautology.eval v=true := by
  cases h : v 0 <;> simp [tautology,CNF.Clause.eval,h]

def spatial : Variable → Bool
  | .place _ | .hole _ => true
  | .counter _ _ => false

def spatialClause (c : CNF.Clause Variable) : Rup.Clause :=
  if c.all (fun l => spatial l.1) then c.relabel varCode else tautology

theorem spatialClause_true (x : Slot → Bool) (c : CNF.Clause Variable)
    (holds : c.eval (valuation x)=true) : (spatialClause c).eval (dimacsValue x)=true := by
  unfold spatialClause
  split
  next geometric =>
    rw [CNF.Clause.eval_relabel]
    obtain ⟨l,hl,on⟩ := List.any_eq_true.mp holds
    apply List.any_eq_true.mpr
    refine ⟨l,hl,?_⟩
    have only := List.all_eq_true.mp geometric l hl
    have agree : dimacsValue x (varCode l.1) = valuation x l.1 := by
      cases h : l.1 with
      | place s => simpa [valuation] using dimacs_place x s
      | hole p => simpa [valuation] using dimacs_hole x p
      | counter p j => simp [h,spatial] at only
    change (dimacsValue x (varCode l.1) == l.2)=true
    rw [agree]
    exact on
  next => exact tautology_true _

inductive Rule where
  | geo (p : Primitive)
  | seed (q : Fin 4) (i : Fin 256)
  | carry (q : Fin 4) (i : Fin 256) (j : Nat)
  | step (q : Fin 4) (i : Fin 256) (j : Nat)
  | overflow (q : Fin 4) (i : Fin 256)
  | pin (p : CellId)
  | cut (c : Cut)
  | invalid

def quadrant (a : Nat) : Fin 4 := ⟨a/256%4,Nat.mod_lt _ (by decide)⟩
def regionIndex (a : Nat) : Fin 256 := ⟨a%256,Nat.mod_lt _ (by decide)⟩

def ruleOf (p : Packet) (t : Tag) : Rule :=
  match t.kind with
  | 0 => .geo (.cover (cellOfCode t.a))
  | 1 => .geo (.conflict (slotOfCode t.a) (slotOfCode (t.a+t.b)))
  | 2 => .geo (.tileHole (slotOfCode t.a) (cellOfCode t.b))
  | 3 => .seed (quadrant t.a) (regionIndex t.a)
  | 4 => .carry (quadrant (t.a/5)) (regionIndex (t.a/5)) (t.a%5)
  | 5 => .step (quadrant (t.a/5)) (regionIndex (t.a/5)) (t.a%5)
  | 6 => .overflow (quadrant t.a) (regionIndex t.a)
  | 7 => .pin (cellOfCode (t.a/2))
  | 8 => match p.cuts[t.a]? with | some c => .cut c | none => .invalid
  | _ => .invalid

def Cut.tree (c : Cut) : PointTree := fun i => (c.nodes[i]?).getD (0,0)

def pointInSlot (t : Slot) (p : CellId) : Bool :=
  let r := (pointOf p).1
  let c := (pointOf p).2
  decide (t.1.val ≤ r ∧ r < t.1.val+3 ∧ t.2.1.val ≤ c ∧ c < t.2.1.val+3 ∧
    (r=t.1.val+2*t.2.2.1.val ∨ c=t.2.1.val+2*t.2.2.2.val))

theorem pointInSlot_iff (t : Slot) (p : CellId) :
    pointInSlot t p = true ↔ pointOf p ∈ slotShape t := by
  rcases t with ⟨r,c,a,b⟩
  simpa [pointInSlot,slotShape] using
    (@mem_shape r.val c.val a.val b.val (pointOf p).1 (pointOf p).2 (by omega) (by omega)).symm

def fastValid : Primitive → Bool
  | .conflict s t => armClash s t
  | .tileHole t p => pointInSlot t p
  | _ => true

theorem fastValid_sound (p : Primitive) (good : fastValid p = true) : p.valid := by
  cases p with
  | conflict s t =>
    have h : s≠t ∧ armOverlap s t := of_decide_eq_true good
    exact ⟨h.1,(armOverlap_iff s t).mp h.2⟩
  | tileHole t p => exact (pointInSlot_iff t p).mp good
  | cover p => trivial
  | seed p => trivial
  | carry p j => trivial
  | step p j => trivial
  | overflow p => trivial

def Rule.clause : Rule → Rup.Clause
  | .geo p => if fastValid p then spatialClause p.clause else tautology
  | .seed q i => [(regionalHole q i,false),(regionalRow q i,true)]
  | .carry q i j =>
    if (0 : Nat) < i.val ∧ j < cap q then [(regionalRow q i-cap q+j,false),(regionalRow q i+j,true)]
    else tautology
  | .step q i j =>
    if (0 : Nat) < i.val ∧ j+1 < cap q then
      [(regionalHole q i,false),(regionalRow q i-cap q+j,false),(regionalRow q i+j+1,true)]
    else tautology
  | .overflow q i =>
    if (0 : Nat) < i.val then [(regionalHole q i,false),(regionalRow q i-1,false)] else tautology
  | .pin p =>
    if (pointOf p).1=16 ∨ (pointOf p).2=16 then [(3845+p.val,false)]
    else if ((pointOf p).1<16 ∧ (pointOf p).2<16) ∨ (16<(pointOf p).1 ∧ 16<(pointOf p).2) then
      [(3845+p.val,decide (pointOf p=(2,3) ∨ pointOf p=(3,0) ∨
        pointOf p=(30,29) ∨ pointOf p=(29,32)))]
    else tautology
  | .cut c =>
    if pointCheck c.target c.tree c.fuel 0 [] then spatialClause (cutClause c.target) else tautology
  | .invalid => tautology

theorem Rule.physical (r : Rule) (x : Slot → Bool) (comp : compatible x)
    (sig : Signature x) (small : (selectedHoles x).card≤14) :
    r.clause.eval (dimacsValue x)=true := by
  cases r with
  | geo p =>
    simp only [Rule.clause]
    split
    next ok => exact spatialClause_true x _ (p.physical (fastValid_sound p ok) comp small)
    next => exact tautology_true _
  | seed q i => exact regional_seed x q i i.isLt
  | carry q i j =>
    simp only [Rule.clause]
    split
    next ok => exact regional_carry x q i j ok.1 i.isLt ok.2
    next => exact tautology_true _
  | step q i j =>
    simp only [Rule.clause]
    split
    next ok => exact regional_step x q i j ok.1 i.isLt ok.2
    next => exact tautology_true _
  | overflow q i =>
    simp only [Rule.clause]
    split
    next ok => exact regional_overflow x sig q i ok i.isLt
    next => exact tautology_true _
  | pin p =>
    simp only [Rule.clause]
    split
    next axis => exact cross_unit x sig p axis
    next =>
      split
      next corner => exact fixed_unit x sig p corner
      next => exact tautology_true _
  | cut c =>
    simp only [Rule.clause]
    split
    next good => exact spatialClause_true x _ (pointCut_physical _ _ _ _ good x comp)
    next => exact tautology_true _
  | invalid => exact tautology_true _

def inputRows (p : Packet) : Array Rup.Clause := p.tags.map fun t => (ruleOf p t).clause

def database (p : Packet) (i : Nat) : Rup.Clause :=
  if h : i < (inputRows p).size then (inputRows p)[i]
  else (p.learned[i-(inputRows p).size]?).getD []

def packetChecked (p : Packet) : Bool :=
  let db := database p
  let m := (inputRows p).size
  Watched.verifyFrom db 8517 p.learned.size m (Watched.prefixState db m 8517)

/-- A successful replay rules out only packings satisfying the p00 signature
and fourteen-hole bound. -/
theorem exclude_of_packet (p : Packet) (ok : packetChecked p=true) :
    ¬ ∃ x, compatible x ∧ Signature x ∧ (selectedHoles x).card≤14 := by
  rintro ⟨x,comp,sig,small⟩
  apply Watched.verifyFrom_sound _ _ _ _ _ ok (dimacsValue x)
  intro i hi
  rw [database,dif_pos hi]
  have hit : i < p.tags.size := by simpa [inputRows] using hi
  simpa only [inputRows,Array.getElem_map] using (ruleOf p p.tags[i]).physical x comp sig small

def serializedChecked (parts : Array String) : Bool :=
  match fromBase64 parts >>= decode with
  | none => false
  | some p => packetChecked p

theorem exclude_of_serialized (parts : Array String) (ok : serializedChecked parts=true) :
    ¬ ∃ x, compatible x ∧ Signature x ∧ (selectedHoles x).card≤14 := by
  cases h : fromBase64 parts >>= decode with
  | none => simp [serializedChecked,h] at ok
  | some p => exact exclude_of_packet p (by simpa only [serializedChecked,h] using ok)

end Packing33Pilot.P00.Capsule
