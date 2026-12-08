import Mathlib

/-!
Transfinite degree pruning on a neighborhood system. Neighborhoods need not be symmetric.
The operator specializes definitionally to the degree operator used with simple graphs.
-/

namespace DegreePruning

open Cardinal Ordinal Set
open scoped Cardinal

variable {V : Type}

def step (κ : Cardinal) (N : V → Set V) : Set V →o Set V where
  toFun S := {v | v ∈ S ∧ κ ≤ #(N v ∩ S : Set V)}
  monotone' := by
    intro S T h v hv
    exact ⟨h hv.1, hv.2.trans (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right _ h))⟩

def layer (κ : Cardinal) (N : V → Set V) (A : Set V) (a : Ordinal) : Set V :=
  OrdinalApprox.gfpApprox (step κ N) A a

theorem zero_layer (κ : Cardinal) (N : V → Set V) (A : Set V) :
    layer κ N A 0 = A := OrdinalApprox.gfpApprox_zero _

theorem successor_layer (κ : Cardinal) (N : V → Set V) (A : Set V) (a : Ordinal) :
    layer κ N A (a+1) = step κ N (layer κ N A a) :=
  OrdinalApprox.gfpApprox_add_one _ (fun _ h => h.1) a

theorem limit_layer (κ : Cardinal) (N : V → Set V) (A : Set V) {a : Ordinal}
    (h : Order.IsSuccLimit a) :
    layer κ N A a = ⋂ b : Set.Iio a, layer κ N A b :=
  OrdinalApprox.gfpApprox_of_isSuccLimit _ h

theorem antitone_layer (κ : Cardinal) (N : V → Set V) (A : Set V) :
    Antitone (layer κ N A) := OrdinalApprox.gfpApprox_anti_right _

theorem large_of_small_exception {κ : Cardinal} (hi : ℵ₀ ≤ κ) {S T B : Set V}
    (small : #B < κ) (cover : S ⊆ T ∪ B) (large : κ ≤ #S) : κ ≤ #T := by
  by_contra! short
  exact (not_lt_of_ge large) ((Cardinal.mk_le_mk_of_subset cover).trans_lt
    ((Cardinal.mk_union_le T B).trans_lt (Cardinal.add_lt_of_lt hi short small)))

/-- Outside the exceptions, the vertices touched by either relation lie in U
and have the same adjacency. The exceptional sets may vary with the vertex. -/
theorem agree_all_stages {κ : Cardinal} (hi : ℵ₀ ≤ κ) (N M : V → Set V)
    (A B U : Set V) (bad : V → Set V)
    (initial : ∀ v ∈ U, (v ∈ A ↔ v ∈ B))
    (small : ∀ v ∈ U, #(bad v) < κ)
    (agree : ∀ v ∈ U, ∀ w ∉ bad v, w ∈ N v ∨ w ∈ M v →
      w ∈ U ∧ (w ∈ N v ↔ w ∈ M v)) (a : Ordinal) :
    ∀ v ∈ U, (v ∈ layer κ N A a ↔ v ∈ layer κ M B a) := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [zero_layer] using initial
  | add_one a ih =>
    intro v hv
    rw [successor_layer, successor_layer]
    change (_ ∧ κ ≤ #(N v ∩ layer κ N A a : Set V)) ↔
      (_ ∧ κ ≤ #(M v ∩ layer κ M B a : Set V))
    apply and_congr (ih v hv)
    constructor
    · intro large
      apply large_of_small_exception hi (small v hv) _ large
      intro w hw
      by_cases e : w ∈ bad v
      · exact Or.inr e
      · obtain ⟨good,eq⟩ := agree v hv w e (Or.inl hw.1)
        exact Or.inl ⟨eq.mp hw.1, (ih w good).mp hw.2⟩
    · intro large
      apply large_of_small_exception hi (small v hv) _ large
      intro w hw
      by_cases e : w ∈ bad v
      · exact Or.inr e
      · obtain ⟨good,eq⟩ := agree v hv w e (Or.inr hw.1)
        exact Or.inl ⟨eq.mpr hw.1, (ih w good).mpr hw.2⟩
  | limit a lim ih =>
    intro v hv
    rw [limit_layer κ N A lim,limit_layer κ M B lim,Set.mem_iInter,Set.mem_iInter]
    exact forall_congr' (fun b => ih b.val b.property v hv)

/-- Each retained vertex may have a small discarded neighborhood, even when
the discarded vertex set as a whole is large. -/
theorem deletion {κ : Cardinal} (hi : ℵ₀ ≤ κ) (N : V → Set V) (U : Set V)
    (small : ∀ v ∈ U, #(N v \ U : Set V) < κ) (a : Ordinal) (v : V) (hv : v ∈ U) :
    v ∈ layer κ N Set.univ a ↔ v ∈ layer κ N U a := by
  apply agree_all_stages hi N N Set.univ U U (fun x => N x \ U)
    (fun x hx => iff_of_true (Set.mem_univ x) hx) small _ a v hv
  intro x _ w clean touched
  have edge := touched.elim id id
  refine ⟨?_, Iff.rfl⟩
  by_contra hu
  exact clean ⟨edge,hu⟩

theorem local_edits {κ : Cardinal} (hi : ℵ₀ ≤ κ) (N M : V → Set V)
    (small : ∀ v, #((N v \ M v) ∪ (M v \ N v) : Set V) < κ) (A : Set V) (a : Ordinal) :
    layer κ N A a = layer κ M A a := by
  ext v
  apply agree_all_stages hi N M A A Set.univ (fun x => (N x \ M x) ∪ (M x \ N x))
    (fun _ _ => Iff.rfl) (fun x _ => small x) _ a v (Set.mem_univ v)
  intro x _ w clean _
  refine ⟨Set.mem_univ w, ?_⟩
  constructor
  · intro h
    by_contra hn
    exact clean (Or.inl ⟨h,hn⟩)
  · intro h
    by_contra hn
    exact clean (Or.inr ⟨h,hn⟩)

/-- At cofinality greater than its degree, a single vertex's surviving
neighborhood has already reached its limit value at an earlier stage. -/
theorem neighborhood_stabilizes (κ : Cardinal) (N : V → Set V) (A : Set V)
    {a : Ordinal} (lim : Order.IsSuccLimit a) (v : V) (few : #(N v) < a.cof) :
    ∃ b < a, N v ∩ layer κ N A b = N v ∩ layer κ N A a := by
  classical
  let L := layer κ N A
  have mono : Antitone L := antitone_layer κ N A
  have witness (w : N v) : ∃ b < a, (w.val ∉ L a → w.val ∉ L b) := by
    by_cases h : w.val ∈ L a
    · exact ⟨0,lim.bot_lt,fun hn => (hn h).elim⟩
    · have hh : ¬ ∀ b : Set.Iio a, w.val ∈ L b := by
        intro all
        apply h
        change w.val ∈ layer κ N A a
        rw [limit_layer κ N A lim,Set.mem_iInter]
        exact all
      obtain ⟨b,hb⟩ := Classical.not_forall.mp hh
      exact ⟨b.val,b.property,fun _ => hb⟩
  choose f bound gone using witness
  let b : Ordinal := ⨆ w : N v, f w
  have hb : b < a := Ordinal.iSup_lt_of_lt_cof few bound
  refine ⟨b,hb,Set.Subset.antisymm ?_ (Set.inter_subset_inter_right _ (mono hb.le))⟩
  intro w hw
  refine ⟨hw.1,?_⟩
  by_contra miss
  let u : N v := ⟨w,hw.1⟩
  exact gone u miss (mono (Ordinal.le_iSup f u) hw.2)

/-- The degree bound alone stabilizes the iteration by the successor
cardinal; raylessness is needed only to identify the fixed point as empty. -/
theorem bounded_degree_fixed (κ μ : Cardinal) (hinf : ℵ₀ ≤ μ) (N : V → Set V)
    (deg : ∀ v, #(N v) ≤ μ) (A : Set V) :
    step κ N (layer κ N A (Order.succ μ).ord) = layer κ N A (Order.succ μ).ord := by
  let a := (Order.succ μ).ord
  have reg := Cardinal.isRegular_succ hinf
  have lim : Order.IsSuccLimit a := Cardinal.isSuccLimit_ord reg.aleph0_le
  apply Set.Subset.antisymm (fun _ h => h.1)
  intro v hv
  have few : #(N v) < a.cof := by
    change #(N v) < (Order.succ μ).ord.cof
    rw [reg.cof_ord]
    exact (deg v).trans_lt (Order.lt_succ μ)
  obtain ⟨b,hb,eq⟩ := neighborhood_stabilizes κ N A lim v few
  have earlier : v ∈ layer κ N A (b+1) :=
    antitone_layer κ N A (Order.succ_le_of_lt hb) hv
  rw [successor_layer] at earlier
  exact ⟨hv,by simpa only [eq] using earlier.2⟩

end DegreePruning
