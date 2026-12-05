import FleetHelpers.LinkCases

namespace FleetHelpers.LinkGeometry
open FleetHelpers.LinkCases FleetHelpers.LinkCertificate

/-- Increasing lexicographic order, with bit zero assigned to [0,1]. -/
def pairs (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (fun b => decide (a < b))).map (fun b => [a,b])

/-- Increasing lexicographic order, with bit zero assigned to [0,1,2]. -/
def triples (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (fun b => decide (a < b))).flatMap fun b =>
      ((List.range n).filter (fun c => decide (b < c))).map (fun c => [a,b,c])

/-- For each present old triple, the three pairs forbidden from occurring
simultaneously in the new vertex's link. -/
def triangleClauses (n base : Nat) : List (List Nat) :=
  ((triples n).zipIdx.filter (fun p => base.testBit p.2)).map fun r =>
    ((pairs n).zipIdx.filter (fun p => p.1.all (fun i => decide (i ∈ r.1)))).map Prod.snd

def rank (t : List Nat) : List (List Nat) → Nat
  | [] => 0
  | e :: es => if t == e then 0 else (rank t es) + 1

def insertNumber (v : Nat) : List Nat → List Nat
  | [] => [v]
  | a :: as => if v ≤ a then v :: a :: as else a :: insertNumber v as

def extensionBit (n base link : Nat) (t : List Nat) : Bool :=
  if n ∈ t then link.testBit (rank (t.erase n) (pairs n))
  else base.testBit (rank t (triples n))

def rename (perm t : List Nat) : List Nat :=
  (t.map (fun i => perm[i]?.getD 0)).foldr insertNumber []

/-- A recorded permutation identifies all triples of a one-vertex extension
with the corresponding triples of the target mask. -/
def MapsTo (n base link target : Nat) (perm : List Nat) : Prop :=
  perm.Perm (List.range (n+1)) ∧ ∀ t ∈ triples (n+1),
    extensionBit n base link t = target.testBit (rank (rename perm t) (triples (n+1)))

instance (n base link target : Nat) (p : List Nat) : Decidable (MapsTo n base link target p) := by
  unfold MapsTo
  infer_instance

def Consistent (s : Stage) : Prop :=
  s.model.size = (pairs s.vertices).length ∧ s.model.budget + s.need = s.model.size ∧
  s.model.clauses = triangleClauses s.vertices s.base ∧
  s.model.listed = s.maps.map Relabel.link ∧
  ∀ a ∈ s.maps, (present s.model.size a.link).length = s.need ∧
    MapsTo s.vertices s.base a.link a.target a.permutation

instance (s : Stage) : Decidable (Consistent s) := by
  unfold Consistent
  infer_instance

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem checked (id : CaseID) : Consistent (stage id) := by
  cases id <;> decide +kernel

def Legal (n base m : Nat) : Prop :=
  ∀ q ∈ triangleClauses n base,
    ∃ i ∈ q, i < (pairs n).length ∧ m.testBit i = false

/-- Classify every legal link of the required exact size and certify its
explicit label permutation. All 13 bases are covered by this statement. -/
theorem classify (id : CaseID) (m : Nat)
    (count : (present (pairs (stage id).vertices).length m).length = (stage id).need)
    (legal : Legal (stage id).vertices (stage id).base m) :
    ∃ a ∈ (stage id).maps,
      present (pairs (stage id).vertices).length a.link =
        present (pairs (stage id).vertices).length m ∧
      MapsTo (stage id).vertices (stage id).base a.link a.target a.permutation := by
  obtain ⟨size,budget,clauses,listed,info⟩ := checked id
  have cnt : (present (stage id).model.size m).length = (stage id).need := by
    rw [size]; exact count
  obtain ⟨z,hz,eqz⟩ := forced_link (stage id).model m (reject id)
    (by rw [cnt,budget]; exact Nat.le_refl _)
    (by
      intro a ha
      rw [listed] at ha
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      exact (info r hr).1.trans cnt.symm)
    (by rw [clauses,size]; exact legal)
  rw [listed] at hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  refine ⟨a,ha,?_,(info a ha).2⟩
  rw [size] at eqz
  exact eqz

def keys : List CaseID := [.c0,.c1,.c2,.c3,.c4,.c5,.c6,.c7,.c8,.c9,.c10,.c11,.c12]

/-- The output representative at each nonempty step belongs to the immediately
following stage of the same certificate. -/
theorem next (id : CaseID) :
    ∀ a ∈ (stage id).maps, ∃ j ∈ keys,
      (stage j).vertices = (stage id).vertices + 1 ∧ (stage j).base = a.target := by
  cases id <;> decide +kernel

theorem no_link_on_nine (id : CaseID) (h9 : (stage id).vertices = 9) (m : Nat)
    (count : (present (pairs (stage id).vertices).length m).length = (stage id).need)
    (legal : Legal (stage id).vertices (stage id).base m) : False := by
  obtain ⟨a,ha,_⟩ := classify id m count legal
  have empty : (stage id).vertices = 9 → (stage id).maps = [] := by
    cases id <;> decide +kernel
  rw [empty h9] at ha
  exact List.not_mem_nil ha

#print axioms classify
#print axioms no_link_on_nine
end FleetHelpers.LinkGeometry
