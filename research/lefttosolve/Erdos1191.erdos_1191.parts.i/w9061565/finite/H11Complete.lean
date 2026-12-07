import H11CrossExclusion
import H11ExceptionalDifferences

namespace H11Complete

open H11Obstruction (mark)
open H11RuzsaCore (coreNat point slot fast)
open H11ExceptionalDifferences (exceptional)

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def Original : Set ℕ := {x | ∃ k < 2049, mark k = x}

private def coreRank (k : ℕ) : Fin 1988 :=
  ⟨(slot (fast (mark k)).val - 1) % 1988, Nat.mod_lt _ (by decide)⟩

private def exRank (k : ℕ) : Fin 61 :=
  ⟨(exceptional.toList.idxOf (mark k)) % 61, Nat.mod_lt _ (by decide)⟩

private def classified (k : ℕ) : Bool :=
  decide (point (coreRank k) = mark k ∨ exceptional[(exRank k).val]! = mark k)

private theorem all_classified : (List.range 2049).all classified = true := by decide

theorem classify {a : ℕ} (ha : a ∈ Original) :
    a ∈ coreNat ∨ ∃ i : Fin 61, exceptional[i.val]! = a := by
  obtain ⟨k,hk,rfl⟩ := ha
  have hp := List.all_eq_true.mp all_classified k (List.mem_range.mpr hk)
  change decide (point (coreRank k) = mark k ∨ exceptional[(exRank k).val]! = mark k) = true at hp
  rcases of_decide_eq_true hp with h | h
  · exact Or.inl ⟨_,h⟩
  · exact Or.inr ⟨_,h⟩

def ExceptionalPair (a b : ℕ) : Prop :=
  ∃ (i : Fin 61) (k : Fin 2049),
    min exceptional[i.val]! (mark k.val) = a ∧ max exceptional[i.val]! (mark k.val) = b

theorem pair_cases {a b : ℕ} (ha : a ∈ Original) (hb : b ∈ Original) (hab : a < b) :
    (a ∈ coreNat ∧ b ∈ coreNat) ∨ ExceptionalPair a b := by
  rcases classify ha with hc | ⟨i,hi⟩
  · rcases classify hb with hd | ⟨i,hi⟩
    · exact Or.inl ⟨hc,hd⟩
    · obtain ⟨k,hk,hv⟩ := ha
      refine Or.inr ⟨i,⟨k,hk⟩,?_,?_⟩
      · exact (congrArg₂ min hi hv).trans (min_eq_right hab.le)
      · exact (congrArg₂ max hi hv).trans (max_eq_left hab.le)
  · obtain ⟨k,hk,hv⟩ := hb
    refine Or.inr ⟨i,⟨k,hk⟩,?_,?_⟩
    · exact (congrArg₂ min hi hv).trans (min_eq_left hab.le)
    · exact (congrArg₂ max hi hv).trans (max_eq_right hab.le)

private theorem distinct_of_min_max {e m a b : ℕ} (hmin : min e m = a)
    (hmax : max e m = b) (hab : a < b) : e ≠ m := by
  rintro rfl
  simp only [min_self, max_self] at hmin hmax
  omega

private theorem cross_impossible {a b c d : ℕ} (hc : c ∈ coreNat) (hd : d ∈ coreNat)
    (e : ExceptionalPair a b) (hab : a < b) (hcd : c < d) (he : b-a = d-c) : False := by
  obtain ⟨i,k,hmin,hmax⟩ := e
  obtain ⟨u,rfl⟩ := hc
  obtain ⟨v,rfl⟩ := hd
  have hne := distinct_of_min_max hmin hmax hab
  apply H11CrossExclusion.cross_exclusion i.val k.val i.isLt k.isLt hne u v
  change point v = point u + (max exceptional[i.val]! (mark k.val) - min exceptional[i.val]! (mark k.val))
  rw [hmin,hmax]
  omega

/-- The positive difference determines the ordered pair of original H11 values. -/
theorem positive_difference_unique {a b c d : ℕ}
    (ha : a ∈ Original) (hb : b ∈ Original) (hc : c ∈ Original) (hd : d ∈ Original)
    (hab : a < b) (hcd : c < d) (he : b-a = d-c) : a = c ∧ b = d := by
  rcases pair_cases ha hb hab with ⟨hac,hbc⟩ | habp
  · rcases pair_cases hc hd hcd with ⟨hcc,hdc⟩ | hcdp
    · have hs := H11RuzsaCore.core_isSidon b hbc d hdc c hcc a hac (by omega)
      rcases hs with hs | hs
      · exact ⟨hs.2.symm,hs.1⟩
      · omega
    · exact (cross_impossible hac hbc hcdp hcd hab he.symm).elim
  · rcases pair_cases hc hd hcd with ⟨hcc,hdc⟩ | hcdp
    · exact (cross_impossible hcc hdc habp hab hcd he).elim
    · obtain ⟨i,k,hmin,hmax⟩ := habp
      obtain ⟨j,l,hmin',hmax'⟩ := hcdp
      have hh := H11ExceptionalDifferences.exceptional_pair_unique i.val j.val k.val l.val
        i.isLt j.isLt k.isLt l.isLt (distinct_of_min_max hmin hmax hab)
        (distinct_of_min_max hmin' hmax' hcd) (by rwa [hmin,hmax,hmin',hmax'])
      exact ⟨hmin.symm.trans (hh.1.trans hmin'), hmax.symm.trans (hh.2.trans hmax')⟩

/-- The set of all 2,049 marks in the original witness is Sidon. -/
theorem original_isSidon : IsSidon Original := by
  intro a ha b hb u hu v hv he
  rcases lt_trichotomy a b with h | h | h
  · have hp := positive_difference_unique ha hb hv hu h (by omega) (by omega)
    exact Or.inr ⟨hp.1,hp.2.symm⟩
  · exact Or.inl ⟨h,by omega⟩
  · have hp := positive_difference_unique hb ha hu hv h (by omega) (by omega)
    exact Or.inr ⟨hp.2,hp.1.symm⟩

private def ordered (k : ℕ) : Bool := decide (mark k < mark (k+1))
private theorem ordered_all : (List.range 2048).all ordered = true := by decide

private theorem ordered_step (k : ℕ) (hk : k+1 < 2049) : mark k < mark (k+1) := by
  have h := List.all_eq_true.mp ordered_all k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

private theorem ordered_between (a n : ℕ) (hn : a+n+1 < 2049) : mark a < mark (a+n+1) := by
  induction n with
  | zero => exact ordered_step a (by omega)
  | succ n ih =>
    have hh := (ih (by omega)).trans (ordered_step (a+n+1) (by omega))
    simpa only [Nat.add_assoc] using hh

theorem original_strictMono : StrictMono (fun i : Fin 2049 => mark i.val) := by
  intro a b hab
  have hh : a.val < b.val := hab
  have hb := b.isLt
  have he : a.val+(b.val-a.val-1)+1 = b.val := by omega
  simpa only [he] using ordered_between a.val (b.val-a.val-1) (by omega)

theorem original_ncard : Original.ncard = 2049 := by
  have hr : Original = Set.range (fun i : Fin 2049 => mark i.val) := by
    ext x
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨⟨k,hk⟩,rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k.val,k.isLt,rfl⟩
  rw [hr]
  simpa using Set.ncard_range_of_injective original_strictMono.injective

theorem finite_horizon :
    IsSidon Original ∧ Original.ncard = 2049 ∧
    (∀ k : Fin 12, 128 * mark (2^k.val) ≤ 149 * ((k.val+1)*4^k.val)) ∧
    (∀ k : Fin 12, 128 * mark (2^k.val) = 149 * ((k.val+1)*4^k.val) ↔ k.val=3) :=
  ⟨original_isSidon, original_ncard, H11Obstruction.bounds_at_all_scales,
    H11Obstruction.unique_binding_scale⟩

end H11Complete
