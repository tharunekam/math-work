import Ruliology.CellularAutomata.Rule30GateTrapWords

/-! Word-count and simulation certificate for the sponsor's gate automaton
intersected with avoidance of the sample pattern for gaps 3,5,3,5,3,5,3.
Each cursor stores a known suffix of the prefix read so far. -/
namespace W51.SponsorTrapProduct

set_option maxRecDepth 8192

open Ruliology.CellularAutomata
open Rule30GateTrap (trapDfaStep trapDfaRun trapDfaAccepts)
open Rule30GateTrapWords (gapWord)

def pattern := gapWord [3,5,3,5,3,5,3]
def old (q : Nat) := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,46,69,70,49,71,72,52,73,55,74,58,61,64,66] : Array Nat).getD q 0
def cursor (q : Nat) := (#[0,0,1,0,1,2,0,2,3,0,1,3,0,4,2,0,5,3,0,6,0,4,1,7,4,0,5,2,8,5,1,6,3,9,6,7,4,10,7,8,5,11,8,9,6,0,12,9,0,13,10,1,14,11,2,15,0,3,16,0,0,17,1,0,18,2,19,3,0,20,0,0,21,0,1,22,2,23,3,24,25,26,27] : Array Nat).getD q 0
def weight (q : Nat) := (#[1000000,816681,275389,638643,253230,300745,444212,276545,328434,231881,253230,302007,212331,146342,276545,183471,159815,302007,200363,174530,183471,146342,218811,132212,58386,200363,159815,238956,144385,63762,218811,174530,260957,157679,69632,132212,101513,172196,76043,144385,110859,188050,83045,157679,121066,118118,87247,90691,128993,95280,99041,140869,104052,108159,153839,113632,118118,168003,124094,128993,183471,135520,140869,200363,147997,153839,161623,168003,118118,58386,183471,128993,63762,200363,140869,69632,153839,76043,168003,83045,90691,99041,108159] : Array Nat).getD q 0
def step (q : Nat) (b : Bool) : Option Nat :=
  let code := (#[2,3,4,5,6,0,7,5,8,0,9,0,10,11,12,0,13,14,0,11,15,0,16,14,10,0,17,0,18,0,19,0,20,0,21,22,0,23,24,25,26,0,27,0,28,0,29,0,30,0,0,31,32,0,33,0,0,34,35,0,28,0,36,25,21,37,38,0,39,0,40,0,41,0,42,0,43,0,0,44,45,0,46,47,0,48,38,0,36,0,49,0,50,0,51,0,0,52,53,0,54,0,55,0,56,0,57,0,58,0,59,0,60,0,61,0,0,62,0,63,64,0,65,0,66,0,0,31,67,0,68,0,69,70,71,0,72,0,73,0,74,0,0,75,76,0,0,31,77,0,78,0,79,0,80,0,61,0,0,81,82,0,83,0,69,0] : Array Nat).getD (2*q+b.toNat) 0
  if code=0 then none else some (code-1)

def words (q : Nat) : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 =>
    ((step q false).map (fun r => (words r n).map (false :: ·))).getD [] ++
    ((step q true).map (fun r => (words r n).map (true :: ·))).getD []

def child (q : Nat) (b : Bool) (value : Nat → Nat) := ((step q b).map value).getD 0

private def sim (q : Nat) (b : Bool) : Bool :=
  let fragment := pattern.take (cursor q) ++ [b]
  match trapDfaStep (old q) b,step q b with
  | none,none => true
  | some _,none => pattern.isSuffixOf fragment
  | some p,some r => decide (r<83 ∧ old r=p) && (pattern.take (cursor r)).isSuffixOf fragment
  | none,some _ => false

private theorem transitions : ∀ q : Fin 83, ∀ b : Bool, sim q b=true := by decide +kernel

private def closed (q : Nat) (b : Bool) : Bool :=
  match step q b with
  | none => true
  | some r => decide (r<83)

private theorem measure : ∀ q : Fin 83,
    closed q false && closed q true && decide (58386≤weight q) &&
    decide (76*(child q false weight+child q true weight) ≤ 83*weight q) := by
  decide +kernel

private theorem next_lt (q : Nat) (hq : q<83) (b : Bool) {r : Nat}
    (h : step q b=some r) : r<83 := by
  have m := measure ⟨q,hq⟩
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at m
  have c : closed q b=true := by cases b <;> first | exact m.1.1.1 | exact m.1.1.2
  simpa [closed,h] using c

private theorem suffix_push {x y : List Bool} (h : x <:+ y) (b : Bool) :
    x++[b] <:+ y++[b] := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t,(List.append_assoc _ _ _).symm⟩

theorem include_from (tail seen : List Bool) (q : Nat) (hq : q<83)
    (suffix : pattern.take (cursor q) <:+ seen)
    (safe : ¬pattern <:+: seen++tail)
    (oldOK : trapDfaAccepts (old q) tail=true) : tail∈words q tail.length := by
  induction tail generalizing q seen with
  | nil => simp [words]
  | cons b xs ih =>
    have ss := suffix_push suffix b
    have cert := transitions ⟨q,hq⟩ b
    cases o : trapDfaStep (old q) b with
    | none => simp [trapDfaAccepts,trapDfaRun,o] at oldOK
    | some p =>
      have nextOK : trapDfaAccepts p xs=true := by
        simpa [trapDfaAccepts,trapDfaRun,o] using oldOK
      cases e : step q b with
      | none =>
        have ends : pattern <:+ pattern.take (cursor q)++[b] := by
          simpa [sim,o,e] using cert
        obtain ⟨v,eq⟩ := ends.trans ss
        apply False.elim (safe ?_)
        exact ⟨v,xs,by rw [eq,List.append_assoc]; rfl⟩
      | some r =>
        have h : (r<83 ∧ old r=p) ∧ pattern.take (cursor r) <:+ pattern.take (cursor q)++[b] := by
          simpa [sim,o,e] using cert
        have childOK := ih (seen++[b]) r h.1.1 (h.2.trans ss)
          (by simpa [List.append_assoc] using safe) (by rw [h.1.2]; exact nextOK)
        cases b <;> simp [words,e,List.mem_append,childOK]

theorem include_clean (w : List Bool) (safe : ¬pattern <:+: w)
    (oldOK : trapDfaAccepts 0 w=true) : w∈words 0 w.length :=
  include_from w [] 0 (by decide) (by decide) (by simpa using safe) oldOK

theorem upper (n q : Nat) (hq : q<83) :
    58386*(words q n).length*76^n ≤ weight q*83^n := by
  induction n generalizing q with
  | zero =>
    have m := measure ⟨q,hq⟩
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at m
    simpa [words] using m.1.2
  | succ n ih =>
    let count := fun r => (words r n).length
    have childBound (b : Bool) :
        58386*child q b count*76^n ≤ child q b weight*83^n := by
      cases e : step q b with
      | none => simp [child,e]
      | some r => simpa only [child,e,Option.map_some,Option.getD_some,count] using ih r (next_lt q hq b e)
    have add := Nat.add_le_add (childBound false) (childBound true)
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.mul_add] at add
    have m := measure ⟨q,hq⟩
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at m
    have len : (words q (n+1)).length = child q false count + child q true count := by
      simp only [words,List.length_append]
      congr 1 <;> cases e : step q _ <;> simp [child,e,count]
    rw [len,Nat.pow_succ,Nat.pow_succ]
    calc 58386*(child q false count+child q true count)*(76^n*76)
          = 76*(58386*(child q false count+child q true count)*76^n) := by ac_rfl
         _ ≤ 76*((child q false weight+child q true weight)*83^n) := Nat.mul_le_mul_left 76 add
         _ = (76*(child q false weight+child q true weight))*83^n := by ac_rfl
         _ ≤ (83*weight q)*83^n := Nat.mul_le_mul_right _ m.2
         _ = _ := by ac_rfl

theorem constrained_count (n : Nat) :
    58386*(words 0 n).length*76^n ≤ 1000000*83^n := upper n 0 (by decide)

#print axioms include_from
#print axioms include_clean
#print axioms upper
#print axioms constrained_count
end W51.SponsorTrapProduct
