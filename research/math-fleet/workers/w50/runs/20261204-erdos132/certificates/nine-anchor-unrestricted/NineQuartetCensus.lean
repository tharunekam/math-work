import Init

namespace Erdos132.NineQuartetCensus

structure Table where
  oldLabels : Nat
  newSites : Nat
  pairs : List Nat
  base : List Nat
  stars : List Nat
  witnesses : List Nat

/-- A four-bit digit indexes one of the at most fourteen lengths in a
complete chart. Old sites have indices 0 through 8. -/
def digit (word index : Nat) : Nat := (word >>> (4*index))%16

def Table.pair (d : Table) (i j : Nat) := digit (d.pairs.getD i 0) j

def Table.spokes (d : Table) (i v : Nat) := digit (d.stars.getD i 0) v

def Table.newPair (d : Table) (i j : Nat) := d.pair (9+i) (9+j)

def Table.frequency (d : Table) (i j k l v : Nat) : Nat :=
  d.base.getD v 0 + d.spokes i v + d.spokes j v + d.spokes k v + d.spokes l v +
    [d.newPair i j,d.newPair i k,d.newPair i l,d.newPair j k,d.newPair j l,d.newPair k l].count v

/-- Colexicographic index of the four chosen sites, all zero-based. -/
def location (i j k l : Nat) := i+j*(j-1)/2+k*(k-1)*(k-2)/6+l*(l-1)*(l-2)*(l-3)/24

def Table.certificate (d : Table) (i j k l : Nat) : Nat :=
  let pos := location i j k l
  (d.witnesses.getD (pos/32) 0 >>> (13*(pos%32)))%8192

def Table.good (d : Table) (i j k l : Nat) : Bool :=
  let code := d.certificate i j k l
  let a := digit code 0
  let b := digit code 1
  let c := digit code 2
  let count := d.frequency i j k l
  if code.testBit 12 then
    decide (d.oldLabels≤a ∧ d.oldLabels≤b ∧ a≠b ∧ 0<count a ∧ 0<count b ∧
      (6≤d.oldLabels ∨ (d.oldLabels≤c ∧ c≠a ∧ c≠b ∧ 0<count c)))
  else
    decide (a≠b ∧ a≠c ∧ b≠c ∧ 0<count a ∧ count a≤13 ∧ 0<count b ∧ count b≤13 ∧
      0<count c ∧ count c≤13)

def Table.checked (d : Table) : Bool :=
  (List.range d.newSites).all fun l => (List.range l).all fun k =>
    (List.range k).all fun j => (List.range j).all fun i => d.good i j k l

theorem alternatives (d : Table) (checked : d.checked=true) {i j k l : Nat}
    (ij : i<j) (jk : j<k) (kl : k<l) (last : l<d.newSites) :
    (∃ a b,d.oldLabels≤a ∧ d.oldLabels≤b ∧ a≠b ∧
      0<d.frequency i j k l a ∧ 0<d.frequency i j k l b ∧
      (6≤d.oldLabels ∨ ∃ c,d.oldLabels≤c ∧ c≠a ∧ c≠b ∧ 0<d.frequency i j k l c)) ∨
    (∃ a b c,a≠b ∧ a≠c ∧ b≠c ∧ 0<d.frequency i j k l a ∧ d.frequency i j k l a≤13 ∧
      0<d.frequency i j k l b ∧ d.frequency i j k l b≤13 ∧
      0<d.frequency i j k l c ∧ d.frequency i j k l c≤13) := by
  have atL := List.all_eq_true.mp checked l (List.mem_range.mpr last)
  have atK := List.all_eq_true.mp atL k (List.mem_range.mpr kl)
  have atJ := List.all_eq_true.mp atK j (List.mem_range.mpr jk)
  have valid := List.all_eq_true.mp atJ i (List.mem_range.mpr ij)
  let code := d.certificate i j k l
  let a := digit code 0
  let b := digit code 1
  let c := digit code 2
  by_cases tag : code.testBit 12=true
  · have all : d.oldLabels≤a ∧ d.oldLabels≤b ∧ a≠b ∧
        0<d.frequency i j k l a ∧ 0<d.frequency i j k l b ∧
        (6≤d.oldLabels ∨ (d.oldLabels≤c ∧ c≠a ∧ c≠b ∧ 0<d.frequency i j k l c)) := by
      apply of_decide_eq_true
      simpa only [Table.good,show d.certificate i j k l=code from rfl,tag,if_pos rfl] using valid
    rcases all with ⟨ha,hb,ab,pa,pb,h⟩
    exact Or.inl ⟨a,b,ha,hb,ab,pa,pb,h.imp_right fun e => ⟨c,e⟩⟩
  · right
    refine ⟨a,b,c,of_decide_eq_true ?_⟩
    simpa only [Table.good,←show d.certificate i j k l=code from rfl,if_neg tag] using valid

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.alternatives
