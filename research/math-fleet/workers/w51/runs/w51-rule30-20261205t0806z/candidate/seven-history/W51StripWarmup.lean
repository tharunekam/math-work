import W51WideStrip
import W51SparseGapRules

/-! The first 27 black driver ticks fix three eastern pairs. This
reduction is an iteration of Rule30PrizeKit's published nine-tick
two-cell reset and works for an arbitrary exterior and initial row. -/
namespace W51.StripWarmup
open W51.SevenHistory W51.StripTemplates W51.SparseWindows W51.SparseGapRules

theorem reset_chain (s : Nat → Int → Bool) (update : Evolves s) (A r : Nat)
    (wall : ∀ t, A≤t → t<A+r → s t 0=true) (k : Nat) (pos : 0<k) (t : Nat)
    (hot : A+9*k≤t) (inside : t≤A+r) :
    s t (2*(k : Int)-1)=false ∧ s t (2*(k : Int))=true := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    have drive (j : Nat) (small : j<9) : s (t-9+j) (2*(k : Int))=true := by
      by_cases zero : k=0
      · subst k
        simpa using wall (t-9+j) (by omega) (by omega)
      · exact (ih (by omega) (t-9+j) (by omega) (by omega)).2
    have pair := W51.BlackWave.pair_nine s update (t-9) (2*(k : Int)) drive
    rwa [show t-9+9=t by omega,show 2*(k : Int)+1=2*((k+1 : Nat) : Int)-1 by omega,
      show 2*(k : Int)+2=2*((k+1 : Nat) : Int) by omega] at pair

def warmed (n : Nat) : Code := ⟨2^(n-5),fun i => 64*i+42⟩

theorem after_black (n : Nat) (width : 5≤n) (s : Nat → Int → Bool) (update : Evolves s)
    (A : Nat) (dark : ∀ t, A≤t → t<A+27 → s t 0=true) :
    member (warmed n) (W51.WideStrip.row n s (A+27)) := by
  let x := W51.WideStrip.row n s (A+27)
  have one := reset_chain s update A 27 dark 1 (by decide) (A+27) (by omega) (by omega)
  have two := reset_chain s update A 27 dark 2 (by decide) (A+27) (by omega) (by omega)
  have three := reset_chain s update A 27 dark 3 (by decide) (A+27) (by omega) (by omega)
  have first : W51.ResetPathExact.Agree 6 x 42 := by
    intro j inside
    dsimp only [x]
    rw [W51.WideStrip.row_bit _ _ _ _ (by omega)]
    have cases_ : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases cases_ with rfl|rfl|rfl|rfl|rfl|rfl
    · exact one.1
    · exact one.2
    · exact two.1
    · exact two.2
    · exact three.1
    · exact three.2
  have low : x%64=42 := W51.ResetPathExact.mod_of_agree first
  have extent : 2^(n+1)=64*2^(n-5) := by
    rw [show n+1=6+(n-5) by omega,Nat.pow_add]
  have bound := W51.WideStrip.row_size n s (A+27)
  change x<2^(n+1) at bound
  rw [extent] at bound
  refine ⟨⟨x/64,by change x/64<2^(n-5); omega⟩,?_⟩
  change 64*(x/64)+42=x
  omega

private theorem take_prefix (s : Nat → Int → Bool) (a : Nat) (u v : List Bool)
    (both : follows s a (u++v)) : follows s a u := by
  induction u generalizing a with
  | nil => trivial
  | cons bit cs ih => exact ⟨both.1,ih (a+1) both.2⟩

theorem force_tail {n : Nat} (width : 5≤n) {cs : List Bool} {B : Code} {bit : Bool}
    (path : W51.WideStrip.Walk n (warmed n) cs B) (known : observes B bit) :
    Forces (List.replicate 27 true++cs) bit := by
  intro s update a both
  have prefix_ := take_prefix s a (List.replicate 27 true) cs both
  have hot := after_black n width s update a (fun t lo hi => by
    have dark := black_at s a 27 prefix_ (t-a) (by omega)
    rwa [show a+(t-a)=t by omega] at dark)
  have rest := drop_prefix s a (List.replicate 27 true) cs both
  rw [List.length_replicate] at rest
  obtain ⟨i,eq⟩ := W51.WideStrip.physical path s update (a+27) hot rest
  rw [List.length_append,List.length_replicate,←Nat.add_assoc]
  exact (W51.WideStrip.row_bit n s (a+27+cs.length) 0 (by omega)).symm.trans
    ((congrArg (fun x : Nat => x.testBit 0) eq).symm.trans (known i))

theorem force_word {n d : Nat} {tail : List Nat} {B : Code} {bit : Bool}
    (width : 5≤n) (path : W51.WideStrip.Walk n (warmed n) (word d tail) B)
    (known : observes B bit) : Forces (word (27+d) tail) bit := by
  have eq : word (27+d) tail=List.replicate 27 true++word d tail := by
    simp only [word,split_black,List.append_assoc]
  rw [eq]
  exact force_tail width path known

#print axioms reset_chain
#print axioms after_black
#print axioms force_tail
#print axioms force_word
end W51.StripWarmup
