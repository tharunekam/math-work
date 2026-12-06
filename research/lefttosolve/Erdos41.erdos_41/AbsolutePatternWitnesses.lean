module
prelude
public import Init

@[expose] public section
namespace Erdos41.AbsolutePatternWitnesses

/-- Enumerate every increasing selection of n supported natural numbers. -/
def selections : Nat → List Nat → List (List Nat)
  | 0,_ => [[]]
  | n+1,r => r.flatMap fun x =>
    (selections n (r.filter fun y => decide (x<y))).map (x::·)

theorem selected (n : Nat) (r q : List Nat) :
    q∈selections n r ↔ q.length=n ∧ (∀y∈q,y∈r) ∧ q.Pairwise (· < ·) := by
  induction n generalizing r q with
  | zero => cases q <;> simp [selections]
  | succ n ih =>
    constructor
    · intro hit
      obtain ⟨x,hx,entered⟩ := List.mem_flatMap.mp hit
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp entered
      obtain ⟨len,inside,strict⟩ := (ih _ _).mp hu
      refine ⟨by simp [len],?_,List.pairwise_cons.mpr ⟨?_,strict⟩⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|tail
        · exact hx
        · exact (List.mem_filter.mp (inside _ tail)).1
      · intro y hy
        exact of_decide_eq_true (List.mem_filter.mp (inside _ hy)).2
    · rintro ⟨len,supp,order⟩
      cases q with
      | nil => simp at len
      | cons x u =>
        apply List.mem_flatMap.mpr
        refine ⟨x,supp x (by simp),List.mem_map.mpr ⟨u,(ih _ _).mpr ?_,rfl⟩⟩
        refine ⟨by simpa using len,?_,(List.pairwise_cons.mp order).2⟩
        intro y hy
        exact List.mem_filter.mpr ⟨supp y (List.mem_cons_of_mem x hy),
          decide_eq_true ((List.pairwise_cons.mp order).1 y hy)⟩

def dot : List Int → List Nat → Int
  | c::cs,x::xs => c*(x:Int)+dot cs xs
  | _,_ => 0

def Occurs (v : List Int) (r : List Nat) : Prop :=
  ∃q : List Nat,q.length=v.length ∧ (∀y∈q,y∈r) ∧ q.Pairwise (· < ·) ∧ dot v q=0

def hits (v : List Int) (r : List Nat) : Bool :=
  (selections v.length r).any fun q => decide (dot v q=0)

theorem hits_iff (v : List Int) (r : List Nat) : hits v r=true ↔ Occurs v r := by
  constructor
  · intro yes
    obtain ⟨q,sel,eq⟩ := List.any_eq_true.mp yes
    obtain ⟨len,sub,order⟩ := (selected _ _ _).mp sel
    exact ⟨q,len,sub,order,of_decide_eq_true eq⟩
  · rintro ⟨q,len,sub,order,eq⟩
    exact List.any_eq_true.mpr ⟨q,(selected _ _ _).mpr ⟨len,sub,order⟩,decide_eq_true eq⟩

def batch1 : List (List Int × List Nat) := [
  ([1,-3,2],[0,41482,62223]),
  ([1,-2,1],[0,20260,40520]),
  ([2,-3,1],[0,20663,61989])]

def batch2 : List (List Int × List Nat) := [
  ([-1,2,-2,1],[0,846,21087,40482]),
  ([1,-3,1,1],[0,20448,20923,40421]),
  ([1,-2,-1,2],[0,40836,41502,61587])]

def batch3 : List (List Int × List Nat) := [
  ([1,-1,-2,2],[0,41448,41638,62362]),
  ([1,-1,-1,1],[0,20478,21279,41757]),
  ([1,1,-3,1],[0,20136,21027,42945])]

def batch4 : List (List Int × List Nat) := [
  ([2,-2,-1,1],[0,20530,20983,62043]),
  ([2,-1,-2,1],[0,20884,21427,63738]),
  ([-1,1,1,-2,1],[0,462,575,21231,41425])]

def batch5 : List (List Int × List Nat) := [
  ([-1,2,-1,-1,1],[0,739,20965,21146,40633]),
  ([1,-2,-1,1,1],[0,20892,21219,22121,40882]),
  ([1,-2,1,-1,1],[0,20729,21465,21612,41605])]

def batch6 : List (List Int × List Nat) := [
  ([1,-1,-2,1,1],[0,20170,20511,21283,39909]),
  ([1,-1,-1,-1,2],[0,41230,42698,43852,63890]),
  ([1,-1,1,-2,1],[0,20360,20403,21333,42623])]

def batch7 : List (List Int × List Nat) := [
  ([1,1,-2,-1,1],[0,20317,20377,21056,41493]),
  ([1,1,-1,-2,1],[0,20118,20415,20687,41671]),
  ([2,-1,-1,-1,1],[0,20683,21117,21746,63546])]

def batch8 : List (List Int × List Nat) := [
  ([-1,1,1,-1,-1,1],[0,748,1203,21289,21922,41260]),
  ([1,-1,-1,-1,1,1],[0,20752,21451,21533,22362,41374]),
  ([1,-1,-1,1,-1,1],[0,20540,21083,21521,22146,42248])]

def batch9 : List (List Int × List Nat) := [
  ([1,-1,1,-1,-1,1],[0,20552,21259,21781,22306,43380]),
  ([1,1,-1,-1,-1,1],[0,20004,20923,21297,21674,43890])]

def examples : List (List Int × List Nat) :=
  batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9

def catalogue : List (List Int) := examples.map Prod.fst

def isolates (e : List Int × List Nat) : Bool :=
  decide (e.2.Pairwise (· < ·)) &&
    catalogue.all fun v => decide (hits v e.2=decide (v=e.1))

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

private theorem checked1 : batch1.all isolates=true := by decide +kernel
private theorem checked2 : batch2.all isolates=true := by decide +kernel
private theorem checked3 : batch3.all isolates=true := by decide +kernel
private theorem checked4 : batch4.all isolates=true := by decide +kernel
private theorem checked5 : batch5.all isolates=true := by decide +kernel
private theorem checked6 : batch6.all isolates=true := by decide +kernel
private theorem checked7 : batch7.all isolates=true := by decide +kernel
private theorem checked8 : batch8.all isolates=true := by decide +kernel
private theorem checked9 : batch9.all isolates=true := by decide +kernel

theorem all_isolate : examples.all isolates=true := by
  simp only [examples,List.all_append,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,Bool.true_and]


theorem count : catalogue.length=26 ∧ catalogue.Nodup := by decide +kernel

/-- For each of the 26 coefficient vectors, there is an increasing row on
which it is precisely the one relation that occurs, even when all strictly
increasing selections of every arity are considered. -/
theorem irredundant (v : List Int) (vs : v∈catalogue) :
    ∃r : List Nat,r.Pairwise (· < ·) ∧ ∀w∈catalogue,Occurs w r ↔ w=v := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp vs
  have ok := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_isolate e he)
  refine ⟨e.2,of_decide_eq_true ok.1,?_⟩
  intro w hw
  have eq := of_decide_eq_true (List.all_eq_true.mp ok.2 w hw)
  rw [←hits_iff,eq]
  exact decide_eq_true_iff

end Erdos41.AbsolutePatternWitnesses
#print axioms Erdos41.AbsolutePatternWitnesses.hits_iff
#print axioms Erdos41.AbsolutePatternWitnesses.count
#print axioms Erdos41.AbsolutePatternWitnesses.irredundant
