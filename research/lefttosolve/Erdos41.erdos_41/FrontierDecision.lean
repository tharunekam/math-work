module

prelude
public import FrontierCandidates
public import FrontierInsertionIff

@[expose] public section

namespace Erdos41.FrontierDecision

/-- A balanced bit scan succeeds when every occupied index satisfies the predicate. -/
theorem all_bits (p : Nat → Bool) (d lo m : Nat) (bound : m<2^(2^d))
    (each : ∀ i, i<2^d → m.testBit i=true → p (lo+i)=true) :
    FrontierSearch.allBits p d lo m=true := by
  induction d generalizing lo m with
  | zero =>
    have sm : m<2 := by simpa using bound
    by_cases hz : m=0
    · simp [FrontierSearch.allBits,hz]
    · have one : m=1 := by omega
      simpa [FrontierSearch.allBits,one] using each 0 (by decide) (by simp [one])
  | succ d ih =>
    let half := 2^d
    let base := 2^half
    have pos : 0<base := Nat.two_pow_pos _
    have size : 2^(d+1)=half+half := by simp [half,Nat.pow_succ,Nat.mul_two]
    have bound' : m<base*base := by simpa only [size,Nat.pow_add,base] using bound
    by_cases zero : m=0
    · simp [FrontierSearch.allBits,zero]
    · simp only [FrontierSearch.allBits,zero,↓reduceIte,Bool.and_eq_true_iff]
      constructor
      · apply ih lo (m%base) (Nat.mod_lt _ pos)
        intro i hi h
        have hb : m.testBit i=true := by simpa [base,Nat.testBit_mod_two_pow,show i<half from hi] using h
        exact each i (by rw [size]; change i<half at hi; omega) hb
      · apply ih (lo+half) (m >>> half) ((Nat.shiftRight_eq_div_pow _ _).symm ▸ (Nat.div_lt_iff_lt_mul pos).mpr bound')
        intro i hi h
        have hb : m.testBit (half+i)=true := by simpa [Nat.testBit_shiftRight] using h
        have lt : half+i<2^(d+1) := by rw [size]; change i<half at hi; omega
        simpa [Nat.add_assoc] using each (half+i) lt hb

private theorem bad_bit (p : Nat → Bool) (d m : Nat) (bound : m<2^(2^d))
    (h : FrontierSearch.allBits p d 0 m=false) : ∃i, m.testBit i=true ∧ p i=false := by
  classical
  apply Classical.byContradiction
  intro no
  have yes := all_bits p d 0 m bound (by
    intro i hi hb
    cases hv : p i with
    | true => simpa using hv
    | false => exact False.elim (no ⟨i,hb,hv⟩))
  simp [h] at yes

private theorem mask_bound (cap : Nat) (r : List Nat) :
    FrontierSearch.available FrontierBitset.blocked cap r < 2^(2^(cap.log2+1)) := by
  let m := 2^(cap+1)-1
  have p := Nat.two_pow_pos (cap+1)
  have lm : m<2^(cap+1) := by dsimp [m]; omega
  have cb := Nat.lt_log2_self (n:=cap)
  apply Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow lm (Nat.lt_of_le_of_lt Nat.and_le_left lm))
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem constraints (cap : Nat) (r : List Nat) (x : Nat)
    (hit : (FrontierSearch.available FrontierBitset.blocked cap r).testBit x=true) :
    x≤cap ∧ (RootedFrontier.lowerMask r).testBit x=false ∧ (FrontierBitset.blocked r).testBit x=false := by
  by_cases t : x<cap+1
  · refine ⟨by omega,?_⟩
    cases hlo : (RootedFrontier.lowerMask r).testBit x <;>
      cases hb : (FrontierBitset.blocked r).testBit x <;>
      simp_all [FrontierSearch.available]
  · simp [FrontierSearch.available,t] at hit

private theorem above_of_lower (r : List Nat) (x : Nat) (dec : r.Pairwise (· > ·))
    (clear : (RootedFrontier.lowerMask r).testBit x=false) : ∀ a∈r, a<x := by
  cases r with
  | nil => simp
  | cons b bs =>
    have lt : b<x := by
      apply Classical.byContradiction
      intro bad
      have t : x<b+1 := by omega
      simp [RootedFrontier.lowerMask,t] at clear
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hb
    · exact lt
    · exact Nat.lt_trans ((List.pairwise_cons.mp dec).1 a hb) lt

private theorem singleton (s : Nat) : PrefixTransplant.B3 (fun z => z∈[s]) := by
  intro l r hl hr hls hrs _
  have a : l=List.replicate 3 s := List.eq_replicate_iff.mpr ⟨hls,fun z hz => by simpa using hl z hz⟩
  have b : r=List.replicate 3 s := List.eq_replicate_iff.mpr ⟨hrs,fun z hz => by simpa using hr z hz⟩
  rw [a,b]

private theorem insert_valid (r : List Nat) (x : Nat)
    (hp : PrefixTransplant.B3 (fun z => z∈r)) (above : ∀a∈r,a<x)
    (one : (FrontierBitset.blocked r).testBit x=false)
    (two : (FrontierExactBitset.twiceMask r).testBit (2*x)=false) :
    PrefixTransplant.B3 (fun z => z∈x::r) := by
  cases r with
  | nil => exact singleton x
  | cons a r => exact (FrontierInsertionIff.insert_iff (a::r) x a (by simp) hp above).mpr ⟨one,two⟩

/-- Every surviving terminal branch in the exact checker yields a genuinely
B₃ extension meeting all deadlines. -/
theorem of_false (deadline : Nat → Nat) (k depth : Nat) (r : List Nat)
    (dec : r.Pairwise (· > ·)) (hp : PrefixTransplant.B3 (fun z => z∈r))
    (survives : FrontierCandidates.empty deadline k depth r=false) :
    ∃ xs : List Nat, xs.length=k ∧ RootedFrontier.Follows deadline depth r xs ∧
      PrefixTransplant.B3 (fun z => z∈xs.reverse++r) := by
  induction k generalizing depth r with
  | zero => exact ⟨[],rfl,trivial,by simpa using hp⟩
  | succ k ih =>
    let t := FrontierExactBitset.twiceMask r
    let cap := deadline (depth+1)
    obtain ⟨x,hit,bad⟩ := bad_bit
      (fun z => t.testBit (2*z) || FrontierCandidates.empty deadline k (depth+1) (z::r))
      (cap.log2+1) (FrontierSearch.available FrontierBitset.blocked cap r) (mask_bound cap r) survives
    obtain ⟨limit,lo,one⟩ := constraints cap r x hit
    have above := above_of_lower r x dec lo
    have both := Bool.or_eq_false_iff.mp bad
    have hnext := insert_valid r x hp above one both.1
    obtain ⟨xs,hlen,hf,hb⟩ := ih (depth+1) (x::r)
      (List.pairwise_cons.mpr ⟨above,dec⟩) hnext both.2
    exact ⟨x::xs,by simp [hlen],⟨above,limit,hf⟩,by simpa [List.reverse_cons,List.append_assoc] using hb⟩

/-- Boolean emptiness is equivalent to mathematical nonexistence, for
arbitrary finite deadlines and any decreasing B₃ seed, including the empty seed. -/
theorem empty_iff (deadline : Nat → Nat) (k depth : Nat) (r : List Nat)
    (dec : r.Pairwise (· > ·)) (hp : PrefixTransplant.B3 (fun z => z∈r)) :
    FrontierCandidates.empty deadline k depth r=true ↔
      ¬∃ xs : List Nat, xs.length=k ∧ RootedFrontier.Follows deadline depth r xs ∧
        PrefixTransplant.B3 (fun z => z∈xs.reverse++r) := by
  constructor
  · rintro h ⟨xs,hl,hf,hb⟩
    exact FrontierCandidates.refutes hb deadline k depth r xs h
      (fun _ ha => List.mem_append_right _ ha)
      (fun _ ha => List.mem_append_left _ (by simpa using ha)) hl hf
  · intro no
    cases h : FrontierCandidates.empty deadline k depth r with
    | true => rfl
    | false => exact False.elim (no (of_false deadline k depth r dec hp h))

end Erdos41.FrontierDecision
#print axioms Erdos41.FrontierDecision.of_false
#print axioms Erdos41.FrontierDecision.empty_iff
