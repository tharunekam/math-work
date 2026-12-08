module
prelude
public import FastLookup
public import Init.Data.List.MinMax
public import Init.Data.List.Lemmas
@[expose] public section
namespace WitegPrimePoolCover
open WitegFiniteAbundance WitegFastLookup

/-- A zero witness retains a number; a positive witness certifies compositeness. -/
structure Entry where
  p : Nat
  d : Nat
  witness : Nat

def pair (e : Entry) : Nat × Nat := (e.p,e.d)

def early (w p : Nat) : Bool :=
  decide (2100 ≤ p ∧ p ≠ w) && [3,5,7,19].all (fun q => (p+1)%q != 0)

def safe (e : Entry) : Bool :=
  e.witness == 0 || decide (1 < e.witness ∧ e.witness < e.p ∧ e.witness ∣ e.p)

def survivors (es : List Entry) : List (Nat × Nat) :=
  (es.filter (fun e => e.witness == 0)).map pair

def checked (w L : Nat) (tags : List Nat) (es : List Entry) : Bool :=
  decide (fast L w tags (early w) = es.map pair) && es.all safe

/-- All genuine primes in the geometric slab that satisfy the elementary donor
filter survive the checked list, including possible extra retained composites. -/
theorem covers {w L p d : Nat} {tags : List Nat} {es : List Entry}
    (cert : checked w L tags es = true)
    (mem : (p,d) ∈ slabCandidates L w tags (early w))
    (prime : ∀ q, q ∣ p → q = 1 ∨ q = p) : (p,d) ∈ survivors es := by
  obtain ⟨sets,allSafe⟩ := Bool.and_eq_true_iff.mp cert
  rw [slabCandidates_eq_fast,of_decide_eq_true sets] at mem
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  have hp : e.p = p := congrArg Prod.fst eq
  have ok := (List.all_eq_true.mp allSafe) e he
  have zero : e.witness = 0 := by
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · exact beq_iff_eq.mp h
    · obtain ⟨lo,hi,div⟩ := of_decide_eq_true h
      rcases prime e.witness (hp ▸ div) with one | self
      · exact (Nat.lt_irrefl 1 (one ▸ lo)).elim
      · exact (Nat.lt_irrefl p (by simpa only [hp,self] using hi)).elim
  exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,beq_iff_eq.mpr zero⟩,eq⟩

def floorFor (L Z q : Nat) (tags : List Nat) (live : List (Nat × Nat)) : Nat :=
  let charged := live.filter fun pd =>
    1 < pd.2 && (((tags.filter (fun t => pd.2 % t == 0)).min?).getD 0) == q
  max L (max (2*q-1)
    (charged.foldl (fun n pd => min n pd.1) (min (64*L) (2*q*min L Z-1))))

/-- A single certificate checks every dyadic slab in the six-slab
lookahead together with every final per-tag floor used by the numeric prune. -/
def checkedFloors (w L Z : Nat) (tags : List Nat) (es : List (List Entry))
    (floors : List (Nat × Nat)) : Bool :=
  es.length == 6 &&
  ((List.range 6).zip es).all (fun item => checked w (L*2^item.1) tags item.2) &&
  ((tags.map (fun q => (q, floorFor L Z q tags (es.flatMap survivors)))) == floors)

end WitegPrimePoolCover
