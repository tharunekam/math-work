import SixPinClique
import PackedSubword

namespace Erdos132.SixPinPairCensus
open Erdos132.SixPinClique (Bank colors)
open Erdos132.ReflectedPattern (digit)
open Erdos132.PackedSubword (accepts)

def spoke (s i : Nat) : Nat := s/5^i%5
def baseWord (b : Bank) : Nat := b.base.foldr (fun c r=>c+8*r) 0

def pairHue (b : Bank) (s t h x y : Nat) : Nat :=
  let i:=min x y
  let j:=max x y
  if j<6 then digit 6 (baseWord b) i j else
    if i<6 then spoke (if j=6 then s else t) i else h

def observed (b : Bank) (s t h : Nat) (vs : List Nat) : List Nat :=
  vs.flatMap fun i=>(vs.filter (fun j=>decide (i<j))).map (pairHue b s t h i)

def superword (b : Bank) (s t h : Nat) : Nat :=
  (observed b s t h (List.range 8)).foldr (fun c r=>c+8*r) 0

def eligible (b : Bank) (s t h : Nat) : Bool :=
  let vs:=List.range 8
  let all:=observed b s t h vs
  (List.range 5).all (fun c=>decide (all.count c≤13)) &&
    vs.all (fun omitted =>
      let reduced := observed b s t h (vs.erase omitted)
      (List.range 5).all (fun c => reduced.contains c))

structure Ban where
  h : Nat
  n : Nat
  k : Nat
  word : Nat
  sites : Nat
  hues : Nat

structure Join where
  s : Nat
  t : Nat
  bans : List Ban

def Ban.valid (z : Ban) (b : Bank) (s t : Nat) : Bool :=
  decide (0<z.k) && accepts 8 5 z.n z.k (superword b s t z.h) z.word z.sites z.hues

def Join.valid (g : Join) (b : Bank) : Bool :=
  (List.range 5).all (fun h=>!(eligible b g.s g.t h) ||
    ((colors b g.s g.t).contains h || g.bans.any (fun z=>decide (z.h=h)))) &&
  g.bans.all (fun z=>z.valid b g.s g.t)

def tags (b : Bank) : List (Nat × Nat) :=
  b.stars.flatMap fun a=>(b.stars.filter (fun z=>decide (a<z))).map (a, ·)

structure Census where
  bank : Bank
  groups : List Join

def Census.valid (c : Census) : Bool :=
  decide (tags c.bank=c.groups.map (fun g=>(g.s,g.t))) && c.groups.all (fun g=>g.valid c.bank)

theorem Census.alternatives {c : Census} (valid : c.valid=true) {a b h : Nat}
    (ha : a∈c.bank.stars) (hb : b∈c.bank.stars) (lt : a<b) (small : h<5)
    (allowed : eligible c.bank a b h=true) :
    h∈colors c.bank a b ∨ ∃g∈c.groups,∃z∈g.bans,g.s=a ∧ g.t=b ∧ z.h=h ∧ z.valid c.bank a b=true := by
  obtain ⟨coverage,checked⟩:=Bool.and_eq_true_iff.mp valid
  have pair : (a,b)∈tags c.bank := List.mem_flatMap.mpr
    ⟨a,ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true lt⟩,rfl⟩⟩
  rw [of_decide_eq_true coverage] at pair
  obtain ⟨g,hg,eq⟩:=List.mem_map.mp pair
  have first : g.s=a := congrArg Prod.fst eq
  have last : g.t=b := congrArg Prod.snd eq
  obtain ⟨options,bans⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked g hg)
  have htest:=List.all_eq_true.mp options h (List.mem_range.mpr small)
  rw [first,last] at htest
  have out : ((colors c.bank a b).contains h || g.bans.any (fun z => decide (z.h=h))) = true := by
    simpa only [allowed,Bool.not_true,Bool.false_or] using htest
  rcases Bool.or_eq_true_iff.mp out with yes|no
  · exact Or.inl (List.contains_iff_mem.mp yes)
  · obtain ⟨z,hz,present⟩:=List.any_eq_true.mp no
    exact Or.inr ⟨g,hg,z,hz,first,last,of_decide_eq_true present,
      by simpa only [first,last] using List.all_eq_true.mp bans z hz⟩

end Erdos132.SixPinPairCensus
#print axioms Erdos132.SixPinPairCensus.Census.alternatives
