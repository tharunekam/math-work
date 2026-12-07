prelude
import FleetHelpers.PhysicalEightMap
import FleetHelpers.MarkedNineTransfer
namespace FleetHelpers.ActualEightLink
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedRelabelling
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.MarkedLinkTransport
open FleetHelpers.PhysicalEightMap
open FleetHelpers.MarkedFamilyBounds
abbrev R := Nat × List Nat × Nat × List Nat

def ptr (i : Nat) : Nat := FleetHelpers.MarkedNineTransfer.linkPairs[i]?.getD 0
def coord (b : Nat → Bool) (i : Nat) : Nat := indicator b (ptr i)
def tri (f : Nat × Nat × Nat) : Nat := (ptr f.1) ||| (ptr f.2.1) ||| (ptr f.2.2)
def contour (i : Nat) : Bool :=
  match eightParents[i]? with
  | none => false
  | some g => every (fun f => g.contains (tri f) &&
      (sides 8 (tri f) == [ptr f.1,ptr f.2.1,ptr f.2.2])) (FleetHelpers.MarkedNineTransfer.faces i)

theorem allContours : every contour [0,1,2] = true := by decide +kernel

private theorem choosePairs (b : Nat → Bool) (ps : List Nat) :
    ((ps.zip (ps.map (indicator b))).filter (fun p => p.2 == 1)).map Prod.fst = ps.filter b := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h : b p <;> simp [indicator, h, ih]

theorem chosenPairs (b : Nat → Bool) (off : b 3 = false) :
    FleetHelpers.MarkedNineTransfer.newLink (coord b) = (FleetHelpers.MarkedCore.masks 8 2).filter b := by
  have weights : FleetHelpers.MarkedNineTransfer.linkWeights (coord b) =
      FleetHelpers.MarkedNineTransfer.linkPairs.map (indicator b) := rfl
  unfold FleetHelpers.MarkedNineTransfer.newLink
  rw [weights,choosePairs]
  change FleetHelpers.MarkedNineTransfer.linkPairs.filter b =
    (3::FleetHelpers.MarkedNineTransfer.linkPairs).filter b
  simp [off]

private theorem threeCost (b : Nat → Bool) (a d c : Nat)
    (missing : ∃ t∈[a,d,c], b t = false) : indicator b a + (indicator b d + indicator b c) ≤ 2 := by
  obtain ⟨t,ht,absent⟩ := missing
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> cases x : b a <;> cases y : b d <;> cases z : b c <;> simp_all [indicator]

theorem exactLinkRecord (i : Nat) (valid : i<3) (old : List Nat)
    (listed : eightParents[i]?=some old) (b : Nat → Bool) (size : sumBy (indicator b) (FleetHelpers.MarkedCore.masks 8 2)=17)
    (off : b 3=false) (obstruction : ∀ t∈old, ∃ q∈sides 8 t, b q=false) :
    ∃ r : R, r∈eightToNine ∧ r.1=i ∧ (FleetHelpers.MarkedCore.masks 8 2).filter b=r.2.1 := by
  have member : i∈[0,1,2] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
  have receipts := everyMem allContours member
  have rows : every (fun f => old.contains (tri f) &&
      (sides 8 (tri f) == [ptr f.1,ptr f.2.1,ptr f.2.2])) (FleetHelpers.MarkedNineTransfer.faces i)=true := by
    simpa [contour,listed] using receipts
  have total : FleetHelpers.MarkedNineTransfer.totalLinks (coord b)=17 := by
    change ((((indicator b 5 + (indicator b 6 + indicator b 9)) + (indicator b 10 + (indicator b 12 + indicator b 17))) + ((indicator b 18 + (indicator b 20 + indicator b 24)) + ((indicator b 33 + indicator b 34) + (indicator b 36 + indicator b 40)))) + (((indicator b 48 + (indicator b 65 + indicator b 66)) + ((indicator b 68 + indicator b 72) + (indicator b 80 + indicator b 96))) + ((indicator b 129 + (indicator b 130 + indicator b 132)) + ((indicator b 136 + indicator b 144) + (indicator b 160 + indicator b 192)))))=17
    change indicator b 3 + (indicator b 5 + (indicator b 6 + (indicator b 9 + (indicator b 10 + (indicator b 12 + (indicator b 17 + (indicator b 18 + (indicator b 20 + (indicator b 24 + (indicator b 33 + (indicator b 34 + (indicator b 36 + (indicator b 40 + (indicator b 48 + (indicator b 65 + (indicator b 66 + (indicator b 68 + (indicator b 72 + (indicator b 80 + (indicator b 96 + (indicator b 129 + (indicator b 130 + (indicator b 132 + (indicator b 136 + (indicator b 144 + (indicator b 160 + (indicator b 192 + (0))))))))))))))))))))))))))))=17 at size
    have dead : indicator b 3=0 := by simp [indicator,off]
    simpa only [dead,Nat.zero_add,Nat.add_zero,Nat.add_assoc] using size
  have bounds (j : Nat) (_hj : j<27) : coord b j≤1 := by
    unfold coord indicator
    split <;> omega
  have works (f) (hf:f∈FleetHelpers.MarkedNineTransfer.faces i) :
      FleetHelpers.MarkedNineTransfer.faceCosts (coord b) f ≤ 2 := by
    have cert : tri f∈old ∧ sides 8 (tri f)=[ptr f.1,ptr f.2.1,ptr f.2.2] := by
      simpa using everyMem rows hf
    have block := obstruction (tri f) cert.1
    rw [cert.2] at block
    exact threeCost b _ _ _ block
  obtain ⟨r,hr,hp,hl⟩ := FleetHelpers.MarkedNineTransfer.classifiedLinkRecord i valid _ total bounds works
  rw [chosenPairs b off] at hl
  exact ⟨r,hr,hp,hl⟩

theorem indexFits {α : Type} {i : Nat} {a : α} {xs : List α} (h : xs[i]?=some a) : i<xs.length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have k : xs[i]?=some a := h
      exact Nat.succ_lt_succ (ih k)

theorem actualNineRestriction (p : Nat → Bool) (safe : Ordinary 9 p) (missing : Uncovered 9 p)
    (high : 51 ≤ edgeCount 9 p) :
    ∃ (v : Nat) (r : R) (rho target : List Nat), v∈outside9 ∧ r∈eightToNine ∧
      eightParents[r.1]?=some target ∧ matchesFamily 8 (selectedEdges 8 (restricted v p)) target rho=true ∧
      NamedEight r.1 rho ∧
      (FleetHelpers.MarkedCore.masks 8 2).filter (carried rho (newLink v p))=r.2.1 := by
  obtain ⟨v,hv,oldSize,linkSize⟩ := oldEightOfNine safe missing high
  have ext := nineExtraction p hv
  obtain ⟨ix,rho,tar,hTar,iso,geo,name⟩ :=
    physicalEightMap _ (ext.ordinary safe) (ext.pair missing) (by omega)
  have within : ix<3 := indexFits hTar
  have newPart := transportLink (n:=8) (by decide) iso geo (ext.forbiddenTriangles safe)
  obtain ⟨r,hr,hrp,hnew⟩ := exactLinkRecord ix within tar hTar _
    (newPart.count.trans linkSize) (newPart.mark (ext.missingArc missing)) newPart.avoids
  exact ⟨v,r,rho,tar,hv,hr,by simpa [hrp] using hTar,iso,by simpa [hrp] using name,hnew⟩

#print axioms chosenPairs
#print axioms exactLinkRecord
#print axioms actualNineRestriction
end FleetHelpers.ActualEightLink
