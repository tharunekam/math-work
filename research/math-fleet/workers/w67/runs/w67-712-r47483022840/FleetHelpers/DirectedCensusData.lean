import FleetHelpers.DirectedRowCensus

namespace FleetHelpers.DirectedCensusData
open FleetHelpers.DirectedRowCensus
abbrev V := Fin 13

/-- Source order, ordinary link masks, maximum local fork counts, retained
destination masks, and whole assignments. The assignments are written in
source order and each domain is indexed by its original vertex label. -/
structure Case where
  number : ℕ
  order : List V
  links : List (List ℕ)
  caps : List ℕ
  slack : ℕ
  domains : List (List ℕ)
  assignments : List (List ℕ)

def row (mask : ℕ) : Finset V := Finset.univ.filter (fun i=>mask.testBit i.val)
def Case.ordinary (s : Case) (i j k : V) : Bool := ((s.links.getD i.val []).getD j.val 0).testBit k.val
def Case.cap (s : Case) (i : V) := s.caps.getD i.val 0
def Case.domain (s : Case) (i : V) := (s.domains.getD i.val []).map row
def Case.roster (s : Case) := s.assignments.map (List.map row)
private def bestRow (rows : List (Finset V)) : Finset V :=
  rows.foldr (fun a b=>if b.card≤a.card then a else b) ∅

private def pairs : List V → List (V×V)
  | [] => []
  | i::is => (is.map fun j=>(i,j)) ++ pairs is

/-- Prefer an opposed pair for which each exclusion reduces the maximum
outdegree at its source. This affects only the order of the sound pruning. -/
def pivot (T : List V) (D : Domains V) : Option (V×V) :=
  let best := fun i=>bestRow (D i)
  let left := fun i j=>(best i).card-(bestRow ((D i).filter (fun d=>decide (j∉d)))).card
  let choose := fun (p : V×V) (prior : Option (ℕ×(V×V)))=>
    if p.2∈best p.1 ∧ p.1∈best p.2 then
      let a := left p.1 p.2
      let b := left p.2 p.1
      let score := (if 0<a ∧ 0<b then 100 else 0)+a+b
      match prior with
      | none => some (score,p)
      | some q => if q.1≤score then some (score,p) else prior
    else prior
  ((pairs T).foldr choose none).map Prod.snd

def Case.fuel (s : Case) := if s.slack≤5 then 0 else 156

/-- Four finite checks suffice: all labels occur; the fork slack is valid;
each independent destination set either has a certified smaller score or is
listed; and the complete row search stays within the submitted roster. -/
def Case.Valid (s : Case) : Prop :=
  (∀ i : V,i∈s.order) ∧ capSum s.order s.cap≤97+s.slack ∧
  (∀ i : V,(independentRows (s.ordinary i) (s.order.filter (fun j=>decide (j≠i)))).all
    (fun dst=>decide (forks dst≤s.cap i ∧ (s.cap i≤forks dst+s.slack → dst∈s.domain i)))=true) ∧
  (enumerate pivot s.fuel s.order s.domain 97).all (fun z=>decide (z∈s.roster))=true

instance (s : Case) : Decidable s.Valid := by unfold Case.Valid; infer_instance

theorem Case.covers (s : Case) (verified : s.Valid) (r : V→Finset V)
    (asym : ∀ i j,j∈r i → i∉r j)
    (free : ∀ i j k,j∈r i → k∈r i → s.ordinary i j k=false)
    (enough : 97≤score s.order r) : s.order.map r∈s.roster := by
  obtain ⟨all,budget,localC,globalC⟩ := verified
  exact certified_ordinary s.order s.ordinary all s.domain s.cap 97 s.slack budget
    localC pivot s.fuel s.roster globalC r asym free enough

def labels : List V := [0,1,2,3,4,5,6,7,8,9,10,11,12]

private def triples : List (V×V×V) :=
  labels.flatMap (fun i=>(labels.filter (fun j=>decide (i<j))).flatMap
    (fun j=>(labels.filter (fun k=>decide (j<k))).map (fun k=>(i,j,k))))

private def quartets : List (V×V×V×V) :=
  triples.flatMap (fun (i,j,k)=>(labels.filter (fun l=>decide (k<l))).map (fun l=>(i,j,k,l)))

def Case.ordinaryCheck (s : Case) : Bool :=
  decide ((triples.filter (fun (i,j,k)=>s.ordinary i j k)).length=173) &&
  quartets.all (fun (i,j,k,l)=> !(s.ordinary i j k && s.ordinary i j l &&
    s.ordinary i k l && s.ordinary j k l))

def Case.direction (s : Case) (word : List ℕ) (i : V) := row (word.getD (s.order.idxOf i) 0)

def Case.Witness (s : Case) (word : List ℕ) : Prop :=
  let r := s.direction word
  word.length=13 ∧ (∀ i j : V,j∈r i → i∉r j) ∧
    (∀ i j k : V,j∈r i → k∈r i → s.ordinary i j k=false) ∧ score s.order r=98 ∧
    s.order.map r=word.map row

instance (s : Case) (word : List ℕ) : Decidable (s.Witness word) := by
  unfold Case.Witness
  infer_instance

def Case.Full (s : Case) : Prop :=
  s.Valid ∧ s.ordinaryCheck=true ∧ s.assignments.all (fun w=>decide (s.Witness w))=true

instance (s : Case) : Decidable s.Full := by unfold Case.Full; infer_instance

theorem Case.witness_valid (s : Case) (h : s.Full) (w : List ℕ) (hw : w∈s.assignments) :
    s.Witness w := of_decide_eq_true (List.all_eq_true.mp h.2.2 _ hw)

theorem combine {a b : List Case} (left : ∀ s∈a,s.Full) (right : ∀ s∈b,s.Full) :
    ∀ s∈a++b,s.Full := by
  intro s h
  exact (List.mem_append.mp h).elim (left s) (right s)

end FleetHelpers.DirectedCensusData
