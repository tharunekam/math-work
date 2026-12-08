import LabelledFrontier
namespace PentominoOrdinaryFrontier

def lowPartner (d left band : Nat) : Nat :=
  ((2^d-1) ^^^ (left % 2^d)) ||| (band <<< d)

def farCandidates (d state : Nat) : List Nat :=
  let base := 2^(d+2)
  let a := state/base
  let b := state%base
  (List.range 4).flatMap fun i => (List.range 4).filterMap fun j =>
    let x := lowPartner d b i
    let y := lowPartner d a j
    if b &&& x = 0 ∧ a &&& y = 0 then some (base*x+y) else none

def allowed (r p q : Nat) : Bool :=
  if r=0 then (p==0 && q==3) || (p==3 && q==0)
  else if r=4 then (p==0 && q==2) || (p==2 && q==0)
  else false

def validPair (left right : Nat) : Bool :=
  (List.range 4).all fun q =>
    !right.testBit (phase q 13) || (List.range 4).all fun p =>
      (List.range 6).all fun r =>
        !left.testBit (21*p+15+r) || allowed ((r+15)%6) p q

def validSeams (d modulus : Nat) (buckets : Buckets) (entry : Entry) : Bool :=
  (farCandidates d entry.1).all fun other =>
    validPair entry.2 (labels buckets modulus other)

theorem seam_entry {d modulus state other p q r : Nat} (buckets : Buckets)
    (positive : 0<modulus) (hp : p<4) (hq : q<4) (hr : r<6)
    (cert : ∀ b<modulus, (buckets b).all (validSeams d modulus buckets)=true)
    (left : (labels buckets modulus state).testBit (21*p+15+r)=true)
    (right : (labels buckets modulus other).testBit (phase q 13)=true)
    (partner : other∈farCandidates d state) : allowed ((r+15)%6) p q=true := by
  obtain ⟨value,mem,bit⟩ := seek_witness (buckets (state%modulus)) state (21*p+15+r) left
  have entry := List.all_eq_true.mp (cert (state%modulus) (Nat.mod_lt _ positive)) (state,value) mem
  have joins := List.all_eq_true.mp entry other partner
  have qr := List.all_eq_true.mp joins q (List.mem_range.mpr hq)
  have allP : (List.range 4).all (fun z => (List.range 6).all fun y =>
      !value.testBit (21*z+15+y) || allowed ((y+15)%6) z q)=true := by
    simpa [right] using qr
  have allR := List.all_eq_true.mp allP p (List.mem_range.mpr hp)
  have atR := List.all_eq_true.mp allR r (List.mem_range.mpr hr)
  simpa [bit] using atR

/-- The five row/column bits at a seam are determined by disjointness and
coverage on the low strip; higher overhang bits are carried explicitly. -/
theorem partner_shape (d a b : Nat) (apart : a &&& b=0)
    (filled : (a ||| b) &&& (2^d-1)=2^d-1) :
    b=lowPartner d a (b/2^d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have clear := congrArg (fun x : Nat => x.testBit j) apart
  have cover := congrArg (fun x : Nat => x.testBit j) filled
  by_cases near : j<d
  · have high : ¬j≥d := by omega
    cases av : a.testBit j <;> cases bv : b.testBit j <;>
      simp_all [lowPartner,Nat.testBit_two_pow_sub_one,Nat.testBit_div_two_pow]
  · have high : j≥d := by omega
    have same : j-d+d=j := by omega
    simp [lowPartner,Nat.testBit_two_pow_sub_one,Nat.testBit_div_two_pow,near,high,same]

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.seam_entry
#print axioms PentominoOrdinaryFrontier.partner_shape
