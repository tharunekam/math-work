import H4Range84
import Ends93Cover

/-! A missing red endpoint pair extends the 278-point coloring by a red at 278.
Thus a 28-red upper bound in 93 cells caps the original red population at 83. -/
namespace Green17Cardinality
open Green17Twenty Green17Upper

private theorem count_range_93 (f : Nat → Bool) (i n : Nat) :
    Green17Upper.tally f i n = ((List.range' i n).filter f).length := by
  induction n generalizing i with
  | zero => simp [Green17Upper.tally]
  | succ n ih =>
    rw [List.range'_succ]
    cases col : f i <;> simp [Green17Upper.tally,col,ih,Nat.add_comm]

private theorem card_of_tally93 (r : Fin 278 → Bool) (cap : Nat)
    (limited : Green17Upper.tally (Green17Upper.color r) 0 278 ≤ cap) :
    (redPoints r).card ≤ cap := by
  rw [count_range_93] at limited
  have list_upper : (redIndices r).length ≤ cap := by
    change ((List.range 278).filter (Green17Upper.color r)).length ≤ cap
    rwa [List.range_eq_range']
  have nd : (redIndices r).Nodup := List.nodup_range.filter _
  have h := Finset.card_le_card_of_injOn (s := redPoints r) (t := (redIndices r).toFinset)
    (fun i : Fin 278 => i.val) (by
      intro i hi
      apply List.mem_toFinset.mpr
      refine List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, ?_⟩
      have same : Fin.ofNat 278 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [same]
      exact (Finset.mem_filter.mp hi).2) (by
      intro i _ j _ equal
      exact Fin.ext equal)
  rw [List.toFinset_card_of_nodup nd] at h
  exact Nat.le_trans h list_upper



def withEndpoint (r : Fin 278 → Bool) (i : Nat) := if i=278 then true else color r i

theorem noAP_withEndpoint (r : Fin 278 → Bool) (hr : Green17Dyadic.RedFree r)
    (missing : ¬Green17Dyadic.Conclusion r) : NoAP (withEndpoint r) 279 := by
  intro a d pos fit first middle last
  have low : a<278 := by omega
  have mid : a+d<278 := by omega
  have l : color r a=true := by simpa only [withEndpoint,if_neg (show a≠278 by omega)] using first
  have m : color r (a+d)=true := by simpa only [withEndpoint,if_neg (show a+d≠278 by omega)] using middle
  by_cases top : a+2*d=278
  · apply missing
    refine ⟨⟨d,by omega⟩,pos,?_⟩
    intro t
    have hm : t.val=0 ∨ t.val=1 := by omega
    rcases hm with z|z
    · simpa only [z,Nat.sub_zero,show 278-2*d=a by omega,color] using l
    · simpa only [z,show 2-1=1 by decide,Nat.one_mul,show 278-d=a+d by omega,color] using m
  · have u : color r (a+2*d)=true := by simpa only [withEndpoint,if_neg top] using last
    apply hr ⟨a,by omega⟩ ⟨d,by omega⟩ pos (by dsimp;omega)
    intro t
    change color r (a+t.val*d)=true
    have which : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases which with h|h|h
    · simpa [h] using l
    · simpa [h] using m
    · simpa [h] using u

theorem tally_agrees {r : Fin 278 → Bool} (n s : Nat) (fits : s+n≤278) :
    tally (withEndpoint r) s n=tally (color r) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (if withEndpoint r s then 1 else 0)+tally (withEndpoint r) (s+1) n =
      (if color r s then 1 else 0)+tally (color r) (s+1) n
    rw [show withEndpoint r s=color r s by simp [withEndpoint,show s≠278 by omega],ih (s+1) (by omega)]

theorem upper83_if_missing (checked : Segments.WindowBound 93 28) (r : Fin 278 → Bool)
    (hr : Green17Dyadic.RedFree r) (missing : ¬Green17Dyadic.Conclusion r) : (redPoints r).card≤83 := by
  let f := withEndpoint r
  have ar := noAP_withEndpoint r hr missing
  have band (s : Nat) (fit : s+93≤279) : tally f s 93≤28 := by
    have v := checked _ (Pair.shift ar s 93 fit)
    simpa only [f,shift_tally,Nat.add_zero] using v
  have h0 := band 0 (by decide)
  have h1 := band 93 (by decide)
  have h2 := band 186 (by decide)
  have j1 : tally f 0 186=tally f 0 93+tally f 93 93 := join_tally f 0 93 93
  have j2 : tally f 0 279=tally f 0 186+tally f 186 93 := join_tally f 0 186 93
  have j3 : tally f 0 279=tally f 0 278+tally f 278 1 := join_tally f 0 278 1
  have one : tally f 278 1=1 := by simp [f,tally,withEndpoint]
  have eqn : tally f 0 278=tally (color r) 0 278 := tally_agrees _ _ (by decide)
  apply card_of_tally93 r 83
  omega

#print axioms noAP_withEndpoint
#print axioms upper83_if_missing
end Green17Cardinality

namespace Green17Dyadic
def H4WithRange21To83 : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r → 21≤(redPoints r).card → (redPoints r).card≤83 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → Conclusion r

theorem h4_iff_21_to_83_if_upper (checked : Green17Upper.Segments.WindowBound 93 28) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4WithRange21To83 := by
  rw [h4_iff_range_21_to_84]
  constructor
  · intro h r hr hb lo hi a b t
    exact h r hr hb lo (by omega) a b t
  · intro h r hr hb lo _ a b t
    by_cases done : Conclusion r
    · exact done
    · exact h r hr hb lo (Green17Cardinality.upper83_if_missing checked r hr done) a b t

#print axioms h4_iff_21_to_83_if_upper
end Green17Dyadic
