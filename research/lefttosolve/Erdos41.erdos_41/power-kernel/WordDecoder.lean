module
prelude
public import OrderedSumCheck

@[expose] public section
namespace Erdos41.WordDecoder
open RationalPowerOrder OrderedSumCheck

/-- Verify a sum-to-word decoder on all nondecreasing continuations. The
accumulator stores the reversed prefix, and s its sum. -/
def checks (row : List Nat) (decode : Nat → List Nat) :
    Nat → Nat → Nat → List Nat → Bool
  | 0,_,s,acc => decide (decode s=acc)
  | k+1,lo,s,acc => (row.filter (fun a => lo≤a)).all
      (fun a => checks row decode k a (s+a) (a::acc))

private theorem sound (row : List Nat) (decode : Nat → List Nat) (k : Nat)
    (lo s : Nat) (acc u : List Nat) (h : u∈words row k lo)
    (checked : checks row decode k lo s acc=true) :
    decode (s+u.sum)=u.reverse++acc := by
  induction k generalizing lo s acc u with
  | zero =>
    simp [words] at h
    subst u
    simpa [checks] using checked
  | succ k ih =>
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    have step := (List.all_eq_true.mp checked) a ha
    have continuation := ih a (s+a) (a::acc) v hv step
    simpa [Nat.add_assoc,List.append_assoc] using continuation

theorem certified (row : List Nat) (decode : Nat → List Nat) (k : Nat)
    (checked : checks row decode k 0 0 []=true) : BH k (fun x => x∈row) := by
  intro u v hu hv zu zv eq
  obtain ⟨a,ha,pa⟩ := representative row u k hu zu
  obtain ⟨b,hb,pb⟩ := representative row v k hv zv
  have ca := sound row decode k 0 0 [] a ha checked
  have cb := sound row decode k 0 0 [] b hb checked
  simp only [Nat.zero_add,List.append_nil] at ca cb
  have same := pa.sum_nat.trans (eq.trans pb.sum_nat.symm)
  rw [same,cb] at ca
  have e : b=a := by simpa only [List.reverse_reverse] using congrArg List.reverse ca
  subst b
  exact pa.symm.trans pb

end Erdos41.WordDecoder
#print axioms Erdos41.WordDecoder.certified
