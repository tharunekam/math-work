module
prelude
public import MultiplicityLayers
public import CorePrefix
import Init.RCases
import Init.ByCases
import Init.Omega

@[expose] public section
namespace A154258.Bits.Multiplicity
open A154258.Bits.Core

def PrimeWitness (p n : Nat) : Prop := 2 ≤ p ∧ (∀ a b : Nat, a*b=p → a=1 ∨ b=1) ∧
  p%2=1 ∧ ∃ s t : Nat, 1<s ∧ 1<t ∧ ((fibPair s).1%2=1 ∨ (fibPair t).1%2=1) ∧
  p+(fibPair s).1+(fibPair t).1^2=n

theorem mapped_nodup (n : Nat) (xs : List Nat) (h : xs.Nodup) (bounded : ∀ u∈xs,u≤n) :
    (xs.map (n-·)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
      have h₁ := bounded x (by simp)
      have h₂ := bounded y (by simp [hy])
      change n-y = n-x at eq
      have same : y=x := by omega
      exact notmem (same ▸ hy)
    · exact ih tail (fun y hy => bounded y (by simp [hy]))

theorem marked_fibonacci_shift {P B qs n u : Nat} {rows : List (Nat × Nat × Nat)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (hcut : B < qs^2) (checked : (List.range qs).all (factorTest P B) = true)
    (hrows : rows.all rowTest = true) (mem : u∈rows.map Prod.fst)
    (hu : u≤n) (hn : n≤B) (mark : P.testBit (n-u)=true) : PrimeWitness (n-u) n := by
  obtain ⟨⟨v,s,t⟩,hm,eq⟩ := List.mem_map.mp mem
  change v = u at eq
  subst v
  have hr := List.all_eq_true.mp hrows (u,s,t) hm
  change decide (1<s ∧ 1<t ∧ ((fibPair s).1%2=1 ∨ (fibPair t).1%2=1) ∧
    (fibPair s).1+(fibPair t).1^2=u)=true at hr
  obtain ⟨hs,ht,odd,shift⟩ := of_decide_eq_true hr
  let p := n-u
  change P.testBit p=true at mark
  have hpB : p≤B := by dsimp [p]; omega
  have hp2 : 2≤p := by
    by_cases hh : 2≤p
    · exact hh
    · rcases (show p=0 ∨ p=1 by omega) with z | z
      · simp [z,h0] at mark
      · simp [z,h1] at mark
  have fac := unit_factor_of_mark hp2 hcut checked hpB mark
  have oddp : p%2=1 := by
    have hdiv := Nat.mod_add_div p 2
    by_cases hh : p%2=1
    · exact hh
    · have he : 2*(p/2)=p := by omega
      have hor := fac 2 (p/2) he
      have two : p=2 := by omega
      simp [two,h2] at mark
  exact ⟨hp2,fac,oddp,s,t,hs,ht,odd,by omega⟩

theorem prime_witnesses_of_layer {P B qs cap K n : Nat} {rows : List (Nat × Nat × Nat)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (hcut : B < qs^2) (checked : (List.range qs).all (factorTest P B) = true)
    (hrows : rows.all rowTest = true) (nodup : (rows.map Prod.fst).Nodup)
    (i : Fin (K+1)) (hn : n≤B) (h : ((layers P cap K (rows.map Prod.fst))[i.val]).testBit n=true) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length=i.val ∧ ∀ p∈ps, PrimeWitness p n := by
  obtain ⟨chosen,hd,len,each⟩ := distinct_selection nodup i h
  refine ⟨chosen.map (n-·),mapped_nodup n chosen hd (fun u hu => (each u hu).2.1),
    by simpa only [List.length_map] using len,?_⟩
  intro p hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨mem,le,mark⟩ := each u hu
  exact marked_fibonacci_shift h0 h1 h2 hcut checked hrows mem le hn mark

end A154258.Bits.Multiplicity
#print axioms A154258.Bits.Multiplicity.prime_witnesses_of_layer
