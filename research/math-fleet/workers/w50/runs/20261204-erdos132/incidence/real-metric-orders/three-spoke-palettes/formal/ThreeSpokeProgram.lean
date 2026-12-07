import ThreeSpokeSeed
import ThreeSpokeSplitTable

namespace Erdos132.ThreeSpokeScreen
open Erdos132.ThreeSpokeProfiles Erdos132.ThreeSpokePolynomial

/-- The five surviving polynomials. Their only real roots above one are
2, 3, 3/2, 4 and 3±√3. -/
def residues : List Tape := [[-2,1],[-3,1],[-3,2],[-4,1],[6,-6,1]]
def allowed (t : ℝ) : Prop := ∃p∈residues,value t p=0

def primCandidate (p : Tape) : Tape :=
  let a := strip p
  let g : ℕ := a.foldl (fun k z=>Nat.gcd k z.natAbs) 0
  let s : ℤ := if a.getLast?.getD 0<0 then -(g:ℤ) else (g:ℤ)
  if s=0 then [] else a.map (fun z=>z/s)

def normalized (p : Tape) : Tape :=
  if proportional p (primCandidate p) then primCandidate p else strip p

theorem normalized_zero (p : Tape) {t : ℝ} (h : value t p=0) : value t (normalized p)=0 := by
  unfold normalized
  split
  · rename_i yes
    exact proportional_sound _ _ yes h
  · exact (value_strip _ _).trans h

def rootPass (b : Bank) : ℕ→Tape→Bool
  | 0,_ => false
  | n+1,f =>
    if excludesAboveOne f then true
    else if screen b (could f)=false then true
    else if residues.any (proportional f) then true
    else match splitLookup f with
    | none => false
    | some (g,h) => proportional f (mul g h) && (rootPass b n g && rootPass b n h)

theorem rootPass_sound (b : Bank) (fuel : ℕ) {t : ℝ} (tpos : 1<t) (real : b.Real t)
    (f : Tape) (zero : value t f=0) (ok : rootPass b fuel f=true) : allowed t := by
  induction fuel generalizing f with
  | zero => simp [rootPass] at ok
  | succ n ih =>
    by_cases reject : excludesAboveOne f=true
    · exact False.elim ((excludesAboveOne_sound tpos f reject) zero)
    have sign : excludesAboveOne f=false := Bool.eq_false_iff.mpr reject
    have yes := active_screen b t real f zero
    by_cases hit : residues.any (proportional f)=true
    · obtain ⟨p,hp,div⟩ := List.any_eq_true.mp hit
      exact ⟨p,hp,proportional_sound f p div zero⟩
    have no : residues.any (proportional f)=false := Bool.eq_false_iff.mpr hit
    cases cut : splitLookup f with
    | none => simp [rootPass,sign,yes,no,cut] at ok
    | some pair =>
      obtain ⟨g,h⟩ := pair
      simp only [rootPass,sign,yes,no,cut,Bool.false_eq_true,Bool.true_eq_false,if_false,
        Bool.and_eq_true] at ok
      rcases split_sound f g h ok.1 zero with zg|zh
      · exact ih g zg ok.2.1
      · exact ih h zh ok.2.2

def bankPass (b : Bank) : Bool :=
  !(screen b blank) && (((seeds b).map (fun e=>normalized (compile e))).dedup.all (rootPass b 6))

theorem bankPass_sound (b : Bank) {t : ℝ} (tpos : 1<t) (real : b.Real t)
    (ok : bankPass b=true) : allowed t := by
  obtain ⟨generic,roots⟩ := Bool.and_eq_true.mp ok
  rcases generic_or_seed b t real with impossible|⟨e,mem,z⟩
  · simp [impossible] at generic
  · let f := normalized (compile e)
    have hm : f∈((seeds b).map (fun e=>normalized (compile e))).dedup :=
      List.mem_dedup.mpr (List.mem_map.mpr ⟨e,mem,rfl⟩)
    exact rootPass_sound b 6 tpos real f (normalized_zero _ ((value_compile _ _).trans z))
      (List.all_eq_true.mp roots f hm)

theorem explicit_ratios {t : ℝ} (yes : allowed t) :
    t=2 ∨ t=3 ∨ t=3/2 ∨ t=4 ∨ t=3+Real.sqrt 3 ∨ t=3-Real.sqrt 3 := by
  obtain ⟨p,mem,zero⟩ := yes
  simp only [residues,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · left; norm_num [value] at zero; linarith
  · right; left; norm_num [value] at zero; linarith
  · right; right; left; norm_num [value] at zero; linarith
  · right; right; right; left; norm_num [value] at zero; linarith
  · right; right; right; right
    have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    norm_num [value] at zero
    have f : (t-3-Real.sqrt 3)*(t-3+Real.sqrt 3)=0 := by linear_combination zero-rt
    rcases mul_eq_zero.mp f with h|h
    · left; linarith
    · right; linarith

#print axioms bankPass_sound
#print axioms explicit_ratios
end Erdos132.ThreeSpokeScreen
