import OneSidedUnmerged
import OneSidedMerged

namespace IndependentCoins489584.OneSided

def requiredDepth (q : ℕ) : ℕ :=
  if q≤2 then q else if q=3 then 7 else if q=4 then 8 else if q=5 then 15
  else if q=6 then 19 else 3*q+1

theorem requiredDepth_le {q d : ℕ} (hq : q≤capacity d) : requiredDepth q≤d := by
  unfold requiredDepth
  unfold capacity at hq
  split_ifs at * <;> omega

theorem rank_le_requiredDepth (q : ℕ) : q≤requiredDepth q := by
  unfold requiredDepth; split_ifs <;> omega

theorem Run.guarded_prefixes {m o bs t ds c} (h : Run m o bs t ds c)
    (e : ℕ) (he : e<ds.length) :
    expense m o t (ds.drop e) ≤ capacity (ds.length-e) := by
  induction h generalizing e with
  | leadingHalf =>
    have ee : e=0 := by simpa using he
    subst e; cases m <;> cases o <;> decide
  | leadingCarry =>
    have ee : e=0 := by simpa using he
    subst e; cases m <;> cases o <;> decide
  | @read bs t ds upper prev b low z eq guard ih =>
    cases e with
    | zero =>
      have len := prev.values.1
      simpa [len] using guard
    | succ k =>
      have hk : k<ds.length := by simpa using he
      simpa using ih k hk

theorem Run.leading_digit {m o bs t ds c} (h : Run m o bs t ds c) :
    ∃ ys zs, bs=ys++[true] ∧ ds=zs++[if t then Digit.zero else Digit.pos] := by
  induction h with
  | leadingHalf => exact ⟨[],[],rfl,rfl⟩
  | leadingCarry => exact ⟨[],[],rfl,rfl⟩
  | @read bs t ds upper prev b low z eq guard ih =>
    obtain ⟨ys,zs,hb,hd⟩ := ih
    exact ⟨b::ys,z::zs,by simp [hb],by simp [hd]⟩

private theorem positive_digits {n : ℕ} (hn : 0<n) :
    ∃ xs : List Bool, WordValue bitNat (xs++[true])=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact ⟨[],by simp [one,WordValue,bitNat]⟩
    obtain ⟨xs,eq⟩ := ih (n/2) (by omega) (by omega)
    by_cases even : n%2=0
    · refine ⟨false::xs,?_⟩
      simp [WordValue,bitNat,eq]; omega
    · refine ⟨true::xs,?_⟩
      simp [WordValue,bitNat,eq]; omega

/-- Actual little-endian trits at distinct exponents, together with the genuine
terminal policy, the full room inequality, the longer-side comparison, and all
prefix capacities. No hypothesis on any coin system enters the certificate. -/
theorem guarded_signed_word (merged : Bool) (u : ℕ) (odd : u%2=1) :
    ∃ (o top : Bool) (bs : List Bool) (ds : List Digit),
      Run merged o bs top ds false ∧ WordValue bitNat bs=u ∧ ds.length=bs.length ∧
      topValue top bs.length+WordValue Digit.p ds=u+WordValue Digit.n ds ∧
      2*WordValue Digit.n ds<2^bs.length ∧ WordValue Digit.n ds<u ∧
      2^bs.length≤2*u ∧ u<2^bs.length ∧
      expense merged (!o) top ds≤expense merged o top ds ∧
      (∀ e<ds.length, expense merged o top (ds.drop e)≤capacity (ds.length-e)) ∧
      (∀ e<ds.length, requiredDepth (expense merged o top (ds.drop e))≤ds.length-e) := by
  have existsWord : ∃ bs, WordValue bitNat bs=u ∧ Accepts merged bs := by
    by_cases one : u=1
    · exact ⟨[true],by simp [one,WordValue,bitNat],one_accepted merged⟩
    obtain ⟨xs,hx⟩ := positive_digits (n := u/2) (by omega)
    refine ⟨true::(xs++[true]),?_,?_⟩
    · simp [WordValue,bitNat,hx]; omega
    · cases merged
      · exact Unmerged.book.odd xs
      · exact Merged.book.odd xs
  obtain ⟨bs,val,o,cell⟩ := existsWord
  obtain ⟨top,ds,path,len,eq,half,room,longer⟩ := witness_end cell (by decide)
  obtain ⟨_,_,_,lead,bound⟩ := path.values
  exact ⟨o,top,bs,ds,path,val,len,by simpa [val] using eq,half,by simpa [val] using room,
    by simpa [val] using lead,by simpa [val] using bound,longer,path.guarded_prefixes,fun e he =>
      requiredDepth_le (path.guarded_prefixes e he)⟩

end IndependentCoins489584.OneSided

#print axioms IndependentCoins489584.OneSided.guarded_signed_word
