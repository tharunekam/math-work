import RankedGrid
namespace A154258.RankedGrid

def packed (pages : Array (Array Nat)) (bits per idx : Nat) : Nat :=
  let w := idx / per
  let p := pages[w/32]?.getD #[]
  let a := p[w%32]?.getD 0
  (a >>> ((idx%per)*bits)) % (2^bits)

def span (test : Nat → Bool) (lo count : Nat) : Bool :=
  (List.range count).all (fun u => test (lo+u))

def Valid (test : Nat → Bool) (lo hi : Nat) : Prop := ∀ i, lo≤i → i<hi → test i = true

theorem of_span {test : Nat → Bool} {lo count : Nat} (check : span test lo count=true) :
    Valid test lo (lo+count) := by
  intro i low high
  have d : i-lo<count := by omega
  have h := (List.all_eq_true.mp check) (i-lo) (List.mem_range.mpr d)
  change test (lo+(i-lo))=true at h
  rwa [show lo+(i-lo)=i by omega] at h

theorem join {test : Nat → Bool} {lo mid hi : Nat} (a : Valid test lo mid) (b : Valid test mid hi) :
    Valid test lo hi := by
  intro i low high
  by_cases below : i<mid
  · exact a i low below
  · exact b i (by omega) high

def cells (t : Tables) (k : Nat) : Bool := edge t k && row t k
def labels (t : Tables) (ph k : Nat) : Bool := label t ph (k/300) (k%300)

theorem exclusions {t : Tables} {ph : Nat} (hc : Valid (cells t) 0 t.size)
    (hl : Valid (labels t ph) 0 90000) :
    ∀ {y z u v w : Nat}, A154258.PureGrid.GridPoint ph y → A154258.PureGrid.GridPoint ph z →
      A154258.PureGrid.GridPoint ph u → A154258.PureGrid.GridPoint ph v → A154258.PureGrid.GridPoint ph w →
      y+299992≤z → z≤y+486008 → A154258.PureGrid.Within y z 1 u → A154258.PureGrid.Within y z 2 v →
      A154258.PureGrid.Within y z 3 w → False := by
  apply excludes (t:=t)
  · intro i hi
    have c := hc i (Nat.zero_le _) hi
    simp only [cells,Bool.and_eq_true] at c
    exact c.1
  · intro i hi
    have c := hc i (Nat.zero_le _) hi
    simp only [cells,Bool.and_eq_true] at c
    exact c.2
  · intro i j
    have hi:=i.isLt
    have hj:=j.isLt
    have c:=hl (i.val*300+j.val) (Nat.zero_le _) (by omega)
    change label t ph ((i.val*300+j.val)/300) ((i.val*300+j.val)%300)=true at c
    rwa [show (i.val*300+j.val)/300=i.val by omega,show (i.val*300+j.val)%300=j.val by omega] at c

#print axioms exclusions
end A154258.RankedGrid
