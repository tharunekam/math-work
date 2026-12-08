import SunFiniteCoverage

/-! Interval certificates with one bit per quotient in a fixed class modulo 16. -/

namespace SunResidueMask
open SunFiniteCoverage SunBitset

def quotients (xs : List Nat) (r : Nat) : List Nat :=
  ((xs.filter (fun x => decide (x%16=r))).map (·/16))

private theorem quotient_mem {xs : List Nat} {r q : Nat} (h : q ∈ quotients xs r) :
    ∃ x ∈ xs, x%16 = r ∧ x/16 = q := by
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp h
  obtain ⟨mem, residue⟩ := List.mem_filter.mp hx
  exact ⟨x,mem,of_decide_eq_true residue,eq⟩

def unions (xs : List Nat) : Nat := xs.foldr Nat.lor 0

private theorem unions_sound {xs : List Nat} {j : Nat} (h : (unions xs).testBit j = true) :
    ∃ b ∈ xs, b.testBit j = true := by
  induction xs with
  | nil => simp [unions, Nat.zero_testBit] at h
  | cons b xs ih =>
    change (b ||| unions xs).testBit j = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with yes | tail
    · exact ⟨b, List.mem_cons_self ..,yes⟩
    · obtain ⟨a,mem,ha⟩ := ih tail
      exact ⟨a,List.mem_cons_of_mem _ mem,ha⟩

def twoLists (xs ys : List Nat) : Nat := offsetMask xs (offsetMask ys 1)

private theorem twoLists_sound {xs ys : List Nat} {n : Nat} (h : (twoLists xs ys).testBit n = true) :
    ∃ x ∈ xs, ∃ y ∈ ys, n=x+y := by
  obtain ⟨x,hx,hxn,hb⟩ := (offsetMask_spec xs _ n).mp h
  obtain ⟨y,hy,hyn,hc⟩ := (offsetMask_spec ys _ _).mp hb
  change ((2:Nat)^0).testBit _ = true at hc
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hc
  exact ⟨x,hx,y,hy,by omega⟩

/-- The square residues a and b determine the carry from an offset into its quotient. -/
def row (offsets squares : List Nat) (r a b : Nat) : Nat :=
  offsetMask (quotients (offsets.map (fun t => t+a+b)) r)
    (twoLists (quotients squares a) (quotients squares b))

private theorem row_sound {offsets squares : List Nat} {r a b j : Nat}
    (h : (row offsets squares r a b).testBit j = true) :
    ∃ t ∈ offsets, ∃ x ∈ squares, ∃ y ∈ squares, 16*j+r = t+x+y := by
  obtain ⟨z,hz,hzj,hxy⟩ := (offsetMask_spec _ _ _).mp h
  obtain ⟨xq,hxq,yq,hyq,eq⟩ := twoLists_sound hxy
  obtain ⟨w,hw,hrw,hqw⟩ := quotient_mem hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  obtain ⟨x,hx,hrx,hqx⟩ := quotient_mem hxq
  obtain ⟨y,hy,hry,hqy⟩ := quotient_mem hyq
  exact ⟨t,ht,x,hx,y,hy,by omega⟩

/-- The four possible square residues are individually inexpensive to encode. -/
def classes : List Nat := [0,1,4,9]

def compressed (exponents : List Exponents) (rootBound r : Nat) : Nat :=
  let offsets := exponents.map offset
  let squares := (List.range (rootBound+1)).map (fun x => x^2)
  unions (classes.flatMap (fun a => classes.map (fun b => row offsets squares r a b)))

theorem compressed_sound {exponents : List Exponents} {rootBound r j : Nat}
    (h : (compressed exponents rootBound r).testBit j = true) : Represents (16*j+r) := by
  obtain ⟨v,hv,hb⟩ := unions_sound h
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hv
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨t,ht,x,hx,y,hy,eq⟩ := row_sound hb
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2,u,v,eq⟩

/-- A supplied compressed mask represents the sums for two specified
square classes below the quotient cutoff. -/
abbrev Entry := Nat × Nat × Nat

def entryCorrect (Q : Nat) (squares : List Nat) (e : Entry) : Prop :=
  twoLists (quotients squares e.1) (quotients squares e.2.1) % 2^Q = e.2.2

def supplied (offsets : List Nat) (r : Nat) (entries : List Entry) : Nat :=
  unions (entries.map (fun e =>
    offsetMask (quotients (offsets.map (fun t => t+e.1+e.2.1)) r) e.2.2))

theorem supplied_sound {exponents : List Exponents} {rootBound r j Q : Nat}
    {entries : List Entry} (hj : j < Q)
    (cert : ∀ e ∈ entries, entryCorrect Q ((List.range (rootBound+1)).map (fun x => x^2)) e)
    (h : (supplied (exponents.map offset) r entries).testBit j = true) :
    Represents (16*j+r) := by
  obtain ⟨v,hv,hb⟩ := unions_sound h
  obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hv
  obtain ⟨z,hz,hzj,bit⟩ := (offsetMask_spec _ _ _).mp hb
  have c := cert e hem
  unfold entryCorrect at c
  rw [← c, Nat.testBit_mod_two_pow, decide_eq_true (show j-z<Q by omega), Bool.true_and] at bit
  obtain ⟨xq,hxq,yq,hyq,eq⟩ := twoLists_sound bit
  obtain ⟨w,hw,hrw,hqw⟩ := quotient_mem hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  obtain ⟨x,hx,hrx,hqx⟩ := quotient_mem hxq
  obtain ⟨y,hy,hry,hqy⟩ := quotient_mem hyq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨ex,hex,rfl⟩ := List.mem_map.mp ht
  refine ⟨ex.1,ex.2.1,ex.2.2.1,ex.2.2.2,u,v,?_⟩
  change 16*j+r = offset ex + u^2 + v^2
  omega

end SunResidueMask
