prelude
import RingFullSpectrum

namespace Rule30RingCount

def firstWhite (h:Nat) (w:List Bool) := allBlack h w ∧ ringRow w h 0=false

private theorem black_trace (w:List Bool) (k:Nat) :
    allBlack k w ↔ ∀i:Nat,i<k→ringRow w 0 (-(i:Int))=decide (i%2=0) := by
  simpa [allBlack] using Rule30BlackGap.black_iff_checker (ringRow w) (fun _ _=>rfl) 0 k

theorem black_tail (w:List Bool) (k:Nat) (wp:0<w.length) (later:w.length<k) :
    allBlack k w ↔ w.length%2=0 ∧ allBlack w.length w := by
  constructor
  · intro streak
    have bits:=(black_trace w k).mp streak
    have first:=bits 0 (by omega)
    have last:=bits w.length later
    have wrap:=ring_wrap w 0
    rw [Nat.zero_add] at wrap
    rw [wrap,first] at last
    refine ⟨?_,fun t ht=>streak t (by omega)⟩
    simpa using last.symm
  · rintro ⟨even,streak⟩
    have bits:=(black_trace w w.length).mp streak
    apply (black_trace w k).mpr
    have full (i:Nat) : ringRow w 0 (-(i:Int))=decide (i%2=0) := by
      induction i using Nat.strongRecOn with
      | _ i ih =>
        by_cases small:i<w.length
        · exact bits i small
        · have old:=ih (i-w.length) (by omega)
          have wrap:=ring_wrap w (i-w.length)
          rw [show i-w.length+w.length=i by omega] at wrap
          rw [wrap,old,show (i-w.length)%2=i%2 by omega]
    exact fun i _=>full i

private theorem zero_counts (n:Nat): countWords n (fun _=>0)=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [countWords,ih]

theorem black_after_wrap (n k:Nat) (np:0<n) (later:n<k) :
    countWords n (fun w=>indicator (allBlack k w))=indicator (n%2=0) := by
  by_cases even:n%2=0
  · have eq:=congr_words n (fun w=>indicator (allBlack k w)) (fun w=>indicator (allBlack n w)) (by
      intro w len
      have r:=black_tail w k (by omega) (by omega)
      rw [len] at r
      simp [r,even])
    rw [eq,trajectory_black_count n n (Nat.le_refl _)]
    simp [indicator,even]
  · have eq:=congr_words n (fun w=>indicator (allBlack k w)) (fun _=>0) (by
      intro w len
      have r:=black_tail w k (by omega) (by omega)
      rw [len] at r
      simp [r,even,indicator])
    rw [eq,zero_counts]
    simp [indicator,even]

private theorem sum_scores (n:Nat) (f g:List Bool→Nat) :
    countWords n f+countWords n g=countWords n (fun w=>f w+g w) := by
  induction n generalizing f g with
  | zero=>rfl
  | succ n ih=>
    have l:=ih (fun w=>f (false::w)) (fun w=>g (false::w))
    have r:=ih (fun w=>f (true::w)) (fun w=>g (true::w))
    simp only [countWords]
    omega

private theorem balance (n h:Nat) :
    countWords n (fun w=>indicator (firstWhite h w))+
    countWords n (fun w=>indicator (allBlack (h+1) w))=countWords n (fun w=>indicator (allBlack h w)) := by
  rw [sum_scores]
  apply congr_words
  intro w _
  have step:allBlack (h+1) w ↔ allBlack h w ∧ ringRow w h 0=true := by
    constructor
    · intro hs;exact ⟨fun t lt=>hs t (by omega),hs h (by omega)⟩
    · rintro ⟨hs,last⟩ t lt
      by_cases eq:t=h
      · rwa [eq]
      · exact hs t (by omega)
  by_cases wh:allBlack h w <;> cases bit:ringRow w h 0 <;>
    simp [firstWhite,step,wh,bit,indicator]

/-- Every time including initial time and all times after periodic wrap. -/
theorem all_first_white_counts (n h:Nat) (np:0<n) :
    countWords n (fun w=>indicator (firstWhite h w))=
      if h<n then 2^(n-1-h) else indicator (h=n ∧ n%2=1) := by
  have b:=balance n h
  by_cases lt:h<n
  · rw [if_pos lt]
    rw [trajectory_black_count n (h+1) (by omega),trajectory_black_count n h (by omega)] at b
    rw [show n-h=(n-1-h)+1 by omega,Nat.pow_succ,show n-(h+1)=n-1-h by omega] at b
    omega
  · rw [if_neg lt]
    rw [black_after_wrap n (h+1) np (by omega)] at b
    by_cases eq:h=n
    · subst h
      rw [trajectory_black_count n n (Nat.le_refl _)] at b
      by_cases e:n%2=0
      · simp [e,indicator] at b ⊢;omega
      · have o:n%2=1:=by omega
        simp [o,indicator] at b ⊢
        omega
    · rw [black_after_wrap n h np (by omega)] at b
      rw [show indicator (h=n ∧ n%2=1)=0 by simp [indicator,eq]]
      omega

end Rule30RingCount
#print axioms Rule30RingCount.black_after_wrap
#print axioms Rule30RingCount.all_first_white_counts
