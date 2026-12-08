module
prelude
public import AllFloors5849
public import CoveredBranch
@[expose] public section
namespace WitegRow5849
open WitegPrimePoolCover WitegCoveredBranch WitegPruneArithmetic WitegForest

def effective (s : State) : Nat :=
  WitegSlabJump.jump s.lower (s.ratio.num*WitegForest.target.den)
    (s.ratio.den*WitegForest.target.num)

def lowerFlag (s : State) : Bool :=
  WitegPruneRow5849.lows.any fun r => r.num == s.ratio.num && r.den == s.ratio.den

def upperFlag (s : State) : Bool :=
  WitegPruneRow5849.levels.any fun l =>
    2^l.exponent == effective s && l.blocks.any fun b =>
      (b.floors.map Prod.fst == s.tags) && b.rows.any fun o =>
        o.upperLeaf && 2^o.rawExponent == s.lower &&
        o.ratio.num == s.ratio.num && o.ratio.den == s.ratio.den

/-- The exact usable dyadic search range and a positive gap before an expansion. -/
def CanExpand (s : State) : Prop :=
  s.ratio.lt WitegForest.target = true ∧
  (if WitegPruneRow5849.cfg.residue then 2*effective s ≤ 4*(2^WitegPruneRow5849.cfg.zExp)-1
   else effective s < 2^WitegPruneRow5849.cfg.zExp)

/-- The three geometric premises required to interpret the certified row for
a chosen realization predicate. Every finite state, charge floor, and child
relation used by this theorem is then checked using only the listed row. -/
structure LocalSound (R : State → Prop) : Prop where
  lower : ∀ s, lowerFlag s = true → ¬ R s
  upper : (∀ l ∈ WitegPruneRow5849.levels, HasFloors l) →
    ∀ s, upperFlag s = true → ¬ R s
  branches : ∀ s es, CanExpand s → checked 5849 (effective s) s.tags es = true → R s →
    ∃ t, some t ∈ coveredChildren (effective s) s es ∧ R t

def avoided (R : State → Prop) : Option State → Prop
  | none => True
  | some s => ¬ R s

theorem first_checked {w L Z : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (h : checkedFloors w L Z tags es floors = true) :
    checked w L tags (es.getD 0 []) = true := by
  cases es with
  | nil => simp [checkedFloors] at h
  | cons head tail =>
    have hj : (0,head) ∈ (List.range 6).zip (head::tail) := List.Mem.head _
    have result := checkedSlab h hj
    simpa only [Nat.pow_zero, Nat.mul_one, List.getD_cons_zero] using result

theorem shrink {R : State → Prop} (sound : LocalSound R) {s : State} {e : List Entry}
    {cs : List (Option State)} (guard : CanExpand s) (cert : checked 5849 (effective s) s.tags e = true)
    (hs : coveredChildren (effective s) s e = cs)
    (out : ∀ c ∈ cs, avoided R c) : ¬ R s := by
  intro real
  obtain ⟨t,mem,ht⟩ := sound.branches s e guard cert real
  exact out (some t) (hs ▸ mem) ht
end WitegRow5849
