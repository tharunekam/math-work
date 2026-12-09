import Mathlib

/- Source module: GhostEdge -/
noncomputable section

open Set
open scoped BigOperators

namespace WastlundGhostEdge

variable {R C : Type*} [DecidableEq R] [DecidableEq C]

/-- An ordinary row has capacity one. The ghost row, represented by none, has
unlimited capacity. Each column has capacity one. -/
structure Legal (s : Finset (Option R × C)) : Prop where
  col : ∀ {a b}, a ∈ s → b ∈ s → a.2 = b.2 → a = b
  row : ∀ {a b}, a ∈ s → b ∈ s → a.1 ≠ none → a.1 = b.1 → a = b

theorem Legal.mono {s t : Finset (Option R × C)} (hs : Legal s) (ht : t ⊆ s) : Legal t :=
  ⟨fun ha hb => hs.col (ht ha) (ht hb), fun ha hb => hs.row (ht ha) (ht hb)⟩

theorem Legal.insertGhost {s : Finset (Option R × C)} (hs : Legal s) (b : C)
    (avoid : ∀ a ∈ s, a.2 ≠ b) : Legal (insert (none, b) s) := by
  constructor
  · intro x y hx hy he
    rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
    · rfl
    · exact (avoid y hy he.symm).elim
    · exact (avoid x hx he).elim
    · exact hs.col hx hy he
  · intro x y hx hy hn he
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hn rfl).elim
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hn he).elim
    · exact hs.row hx hy hn he

def values (k : ℕ) (w : Option R × C → ℝ) (test : Finset (Option R × C) → Prop) : Set ℝ :=
  {v | ∃ s, Legal s ∧ s.card = k ∧ test s ∧ v = ∑ a ∈ s, w a}

/-- An enabled distinguished ghost edge gives exactly the old full costs or
the smaller costs (with that column deleted) plus its own cost. -/
theorem costFamilies (k : ℕ) (w : Option R × C → ℝ) (b : C) (x : ℝ) :
    values (k+1) (fun a => if a = (none,b) then x else w a) (fun _ => True) =
      values (k+1) w (fun s => (none,b) ∉ s) ∪
       (fun q => q + x) '' values k w (fun s => ∀ a ∈ s, a.2 ≠ b) := by
  classical
  let e : Option R × C := (none,b)
  have hw (s : Finset (Option R × C)) (hn : e ∉ s) :
      (∑ a ∈ s, if a = (none,b) then x else w a) = ∑ a ∈ s, w a := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    have h : a ≠ (none,b) := fun h => hn (show (none,b) ∈ s from h ▸ ha)
    simp [h]
  ext v
  constructor
  · rintro ⟨s, hs, hn, _, rfl⟩
    by_cases he : e ∈ s
    · right
      let t := s.erase e
      have hne : e ∉ t := Finset.notMem_erase _ _
      have hsub : t ⊆ s := Finset.erase_subset _ _
      have hav : ∀ a ∈ t, a.2 ≠ b := by
        intro a ha heq
        have hae : a = e := hs.col (hsub ha) he heq
        exact hne (hae ▸ ha)
      have hcard : t.card = k := by
        simp [t, Finset.card_erase_of_mem he, hn]
      refine ⟨∑ a ∈ t, w a, ⟨t, hs.mono hsub, hcard, hav, rfl⟩, ?_⟩
      have hi : insert e t = s := Finset.insert_erase he
      rw [← hi, Finset.sum_insert hne, hw t hne]
      simp [e, add_comm]
    · left
      exact ⟨s, hs, hn, he, hw s he⟩
  · rintro (⟨s, hs, hn, he, rfl⟩ | ⟨q, ⟨s, hs, hn, hav, rfl⟩, rfl⟩)
    · exact ⟨s, hs, hn, trivial, (hw s he).symm⟩
    · have hne : (none,b) ∉ s := fun he => hav _ he rfl
      refine ⟨insert (none,b) s, hs.insertGhost b hav, by simp [hne, hn], trivial, ?_⟩
      rw [Finset.sum_insert hne, hw s hne]
      simp [add_comm]

theorem leastEnabled {A B : Set ℝ} {p v : ℝ} (hp : IsLeast A p) (hv : IsLeast B v) (x : ℝ) :
    IsLeast (B ∪ (fun q => q+x) '' A) (min v (p+x)) := by
  constructor
  · rcases le_total v (p+x) with h | h
    · rw [min_eq_left h]
      exact Or.inl hv.1
    · rw [min_eq_right h]
      exact Or.inr ⟨p, hp.1, rfl⟩
  · rintro y (hy | ⟨q, hq, rfl⟩)
    · exact (min_le_left _ _).trans (hv.2 hy)
    · exact (min_le_right _ _).trans (add_le_add (hp.2 hq) (le_refl x))

theorem integrateEdge (p v t : ℝ) :
    (∫ x in (0:ℝ)..(v-p), t * Real.exp (t*(p+x))) =
      Real.exp (t*v) - Real.exp (t*p) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (t*(p+y)))
      (t * Real.exp (t*(p+x))) x := by
    convert (((hasDerivAt_id x).const_add p).const_mul t).exp using 1 <;> simp [id] <;> ring
  have hc : Continuous (fun x : ℝ => t * Real.exp (t*(p+x))) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := v-p) (fun x _ => hd x) (hc.intervalIntegrable _ _)
  have hpv : p + (v-p) = v := by ring
  simpa [hpv] using h

end WastlundGhostEdge

end

/- Source module: GhostDeletion -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostDeletion

variable {R C : Type*}

def amount (w : R → C → ℝ) (x : C → ℝ) (s : Finset (Option R × C)) : ℝ :=
  ∑ e ∈ s, e.1.elim (x e.2) (fun r => w r e.2)

def enabled (S : Set C) (s : Finset (Option R × C)) : Prop :=
  ∀ c, (none,c) ∈ s → c ∈ S

def best (F : Set (Finset (Option R × C))) (w : R → C → ℝ) (x : C → ℝ)
    (s : Finset (Option R × C)) : Prop :=
  s ∈ F ∧ ∀ t ∈ F, amount w x s ≤ amount w x t

theorem ghostLe (w : R → C → ℝ) (x : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c)
    {s : Finset (Option R × C)} {c : C} (he : (none,c) ∈ s) : x c ≤ amount w x s := by
  classical
  have hn (e : Option R × C) : 0 ≤ e.1.elim (x e.2) (fun r => w r e.2) := by
    rcases e with ⟨o,c⟩
    cases o with
    | none => exact hx c
    | some r => exact hw r c
  exact Finset.single_le_sum (f := fun e : Option R × C => e.1.elim (x e.2) (fun r => w r e.2))
    (fun e _ => hn e) he

theorem cheapWhenBounded (w : R → C → ℝ) (x : C → ℝ) (hw : ∀ r c, 0 ≤ w r c)
    (hx : ∀ c, 0 ≤ x c) {B : ℝ} {s : Finset (Option R × C)} (hb : amount w x s ≤ B) :
    enabled {c | x c ≤ B} s :=
  fun _ he => (ghostLe w x hw hx he).trans hb

/-- The entire collection of optimal physical matchings is preserved by deleting
all expensive ghosts, provided one cheap feasible matching has cost at most B. -/
theorem deleteExpensive (F : Set (Finset (Option R × C))) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (B : ℝ) (s : Finset (Option R × C))
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) :
    best F w x s ↔ best (F ∩ {t | enabled {c | x c ≤ B} t}) w x s := by
  classical
  obtain ⟨base,hbase,hbound⟩ := hfeas
  have useBase := cheapWhenBounded w x hw hx hbound
  constructor
  · rintro ⟨hs,hop⟩
    exact ⟨⟨hs,cheapWhenBounded w x hw hx ((hop base hbase).trans hbound)⟩,
      fun t ht => hop t ht.1⟩
  · rintro ⟨hs,hop⟩
    have small := (hop base ⟨hbase,useBase⟩).trans hbound
    refine ⟨hs.1,fun t ht => ?_⟩
    by_cases h : enabled {c | x c ≤ B} t
    · exact hop t ⟨ht,h⟩
    · have hlarge : B < amount w x t :=
        lt_of_not_ge (fun h' => h (cheapWhenBounded w x hw hx h'))
      exact small.trans hlarge.le

theorem samePrice (S : Set C) (w : R → C → ℝ) (x y : C → ℝ)
    (hxy : ∀ c ∈ S, x c = y c) (s : Finset (Option R × C)) (hs : enabled S s) :
    amount w x s = amount w y s := by
  apply Finset.sum_congr rfl
  rintro ⟨o,c⟩ he
  cases o with
  | none => exact hxy c (hs c he)
  | some r => rfl

/-- An optimizer in a fixed cheap stratum depends only on its enabled costs. -/
theorem readStratum (F : Set (Finset (Option R × C))) (S : Set C)
    (w : R → C → ℝ) (x y : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c)
    (B : ℝ) (hS : {c | x c ≤ B} = S) (hxy : ∀ c ∈ S, x c = y c)
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) (s : Finset (Option R × C)) :
    best F w x s ↔ best (F ∩ {t | enabled S t}) w y s := by
  rw [deleteExpensive F w x hw hx B s hfeas, hS]
  constructor
  · rintro ⟨hs,ho⟩
    refine ⟨hs,fun t ht => ?_⟩
    rw [← samePrice S w x y hxy s hs.2, ← samePrice S w x y hxy t ht.2]
    exact ho t ht
  · rintro ⟨hs,ho⟩
    refine ⟨hs,fun t ht => ?_⟩
    rw [samePrice S w x y hxy s hs.2, samePrice S w x y hxy t ht.2]
    exact ho t ht

def ghostColumns [Fintype C] (s : Finset (Option R × C)) : Finset C := by
  classical
  exact Finset.univ.filter fun c => (none,c) ∈ s

theorem ghostCountCutoff [Fintype C] (F : Set (Finset (Option R × C))) (w : R → C → ℝ)
    (x : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (B : ℝ)
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) (s : Finset (Option R × C)) (hs : best F w x s) :
    (ghostColumns s).card ≤ (Finset.univ.filter fun c => x c ≤ B).card := by
  classical
  obtain ⟨t,ht,hb⟩ := hfeas
  have hen := cheapWhenBounded w x hw hx ((hs.2 t ht).trans hb)
  apply Finset.card_le_card
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hen c (Finset.mem_filter.mp hc).2⟩

end WastlundGhostDeletion

end

/- Source module: GhostPhysical -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostPhysical

open WastlundGhostEdge WastlundGhostDeletion

variable {R C K : Type*} [DecidableEq R] [DecidableEq C]

def rowId (e : Option R × C) : R ⊕ C := e.1.elim (.inr e.2) Sum.inl

def physical (r : R ⊕ C) (c : C) : Option R × C :=
  (Sum.elim some (fun _ => none) r,c)

theorem physical_rowId (e : Option R × C) : physical (rowId e) e.2 = e := by
  rcases e with ⟨o,c⟩
  cases o <;> rfl

def rows (s : Finset (Option R × C)) (hs : Legal s) : s ↪ R ⊕ C := by
  refine ⟨fun e => rowId e.val,?_⟩
  rintro ⟨⟨o,c⟩,hc⟩ ⟨⟨p,d⟩,hd⟩ e
  apply Subtype.ext
  cases o with
  | none =>
    cases p with
    | none => exact hs.col hc hd (Sum.inr.inj e)
    | some q => cases e
  | some q =>
    cases p with
    | none => cases e
    | some u => exact hs.row hc hd (by simp) (congrArg some (Sum.inl.inj e))

def cols (s : Finset (Option R × C)) (hs : Legal s) : s ↪ C :=
  ⟨fun e => e.val.2,fun i j h => Subtype.ext (hs.col i.property j.property h)⟩

def respects (r : K ↪ R ⊕ C) (c : K ↪ C) : Prop := ∀ i y, r i = Sum.inr y → y = c i

theorem respectsRows (s : Finset (Option R × C)) (hs : Legal s) : respects (rows s hs) (cols s hs) := by
  rintro ⟨⟨o,c⟩,hc⟩ y h
  cases o with
  | none => exact (Sum.inr.inj h).symm
  | some r => cases h

def edges [Fintype K] (r : K ↪ R ⊕ C) (c : K ↪ C) : Finset (Option R × C) :=
  Finset.univ.map ⟨fun i => physical (r i) (c i),fun i j h => c.injective (congrArg Prod.snd h)⟩

theorem edges_legal [Fintype K] (r : K ↪ R ⊕ C) (c : K ↪ C) (h : respects r c) :
    Legal (edges r c) := by
  classical
  constructor
  · rintro _ _ hi hj hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    have e := c.injective hc
    subst j
    rfl
  · rintro _ _ hi hj hn hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    have he : r i = r j := by
      cases h₁ : r i with
      | inr d => exact (hn (by simp [physical,h₁])).elim
      | inl a =>
        cases h₂ : r j with
        | inr d => simp [physical,h₁,h₂] at hr
        | inl b => exact congrArg Sum.inl (Option.some.inj (by simpa [physical,h₁,h₂] using hr))
    have eq := r.injective he
    subst j
    rfl

theorem edgesCard [Fintype K] (r : K ↪ R ⊕ C) (c : K ↪ C) :
    (edges r c).card = Fintype.card K := by simp [edges]

theorem roundtrip (s : Finset (Option R × C)) (hs : Legal s) :
    edges (rows s hs) (cols s hs) = s := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    have he : i.val = e := (physical_rowId i.val).symm.trans hi
    exact he ▸ i.property
  · intro he
    exact Finset.mem_map.mpr ⟨⟨e,he⟩, Finset.mem_univ _,physical_rowId e⟩

theorem price [Fintype K] (r : K ↪ R ⊕ C) (c : K ↪ C) (w : R → C → ℝ) (x : C → ℝ) :
    amount w x (edges r c) = ∑ i, (physical (r i) (c i)).1.elim (x (c i)) (fun y => w y (c i)) := by
  classical
  unfold amount edges
  exact Finset.sum_map _ _ _

end WastlundGhostPhysical

end

/- Source module: GhostSwitch -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostSwitch

open WastlundGhostEdge WastlundGhostDeletion

variable {R C : Type*} [DecidableEq R] [DecidableEq C]

def family (k : ℕ) (S : Set C) : Set (Finset (Option R × C)) :=
  {s | Legal s ∧ s.card=k ∧ enabled S s}

def small (k : ℕ) (S : Set C) (b : C) : Set (Finset (Option R × C)) :=
  {s | s ∈ family k S ∧ ∀ e ∈ s, e.2 ≠ b}

theorem enableOne (k : ℕ) (S : Set C) (b : C) (hb : b ∉ S) :
    family (R := R) (k+1) (insert b S) =
      family (k+1) S ∪ (fun s => insert (none,b) s) '' small k S b := by
  classical
  ext s
  constructor
  · rintro ⟨hs,hk,hen⟩
    by_cases h : (none,b) ∈ s
    · right
      let t := s.erase (none,b)
      have hne : (none,b) ∉ t := Finset.notMem_erase _ _
      have hsub : t ⊆ s := Finset.erase_subset _ _
      have avoid (e) (he : e ∈ t) (heq : e.2=b) : False :=
        hne ((hs.col (hsub he) h heq) ▸ he)
      have useT : enabled S t := by
        intro c hc
        rcases hen c (hsub hc) with e | e
        · exact (avoid _ hc e).elim
        · exact e
      exact ⟨t,⟨⟨hs.mono hsub,by simp [t,Finset.card_erase_of_mem h,hk],useT⟩,avoid⟩,
        Finset.insert_erase h⟩
    · left
      refine ⟨hs,hk,fun c hc => ?_⟩
      rcases hen c hc with rfl | hS
      · exact (h hc).elim
      · exact hS
  · rintro (⟨hs,hk,hS⟩ | ⟨t,⟨⟨ht,hk,hS⟩,avoid⟩,rfl⟩)
    · exact ⟨hs,hk,fun c hc => Or.inr (hS c hc)⟩
    · have hne : (none,b) ∉ t := fun h => avoid _ h rfl
      refine ⟨ht.insertGhost b avoid,by simp [hne,hk],fun c hc => ?_⟩
      rcases Finset.mem_insert.mp hc with e | h
      · exact Or.inl (congrArg Prod.snd e)
      · exact Or.inr (hS c h)

theorem attachPrice (w : R → C → ℝ) (x : C → ℝ) (t : Finset (Option R × C))
    (b : C) (hne : (none,b) ∉ t) : amount w x (insert (none,b) t) = x b + amount w x t := by
  classical
  simp [amount,Finset.sum_insert hne]

theorem cheapGhostWins (k : ℕ) (S : Set C) (b : C) (hb : b ∉ S) (w : R → C → ℝ) (x : C → ℝ)
    (p v : Finset (Option R × C)) (hp : best (small k S b) w x p) (hv : best (family (k+1) S) w x v)
    (hlt : x b + amount w x p < amount w x v) :
    best (family (k+1) (insert b S)) w x (insert (none,b) p) ∧
    ∀ t, best (family (k+1) (insert b S)) w x t →
      ∃ q, best (small k S b) w x q ∧ t=insert (none,b) q := by
  classical
  rw [enableOne k S b hb]
  have hpne : (none,b) ∉ p := fun h => hp.1.2 _ h rfl
  have hprice := attachPrice w x p b hpne
  have hopt : best (family (k+1) S ∪ (fun s => insert (none,b) s) '' small k S b)
      w x (insert (none,b) p) := by
    refine ⟨Or.inr ⟨p,hp.1,rfl⟩,?_⟩
    rintro t (ht | ⟨q,hq,rfl⟩)
    · exact hprice.trans_le (hlt.le.trans (hv.2 t ht))
    · rw [hprice,attachPrice w x q b (fun h => hq.2 _ h rfl)]
      exact add_le_add_right (hp.2 q hq) _
  refine ⟨hopt,?_⟩
  intro t ht
  rcases ht.1 with hold | ⟨q,hq,rfl⟩
  · have hle := (hv.2 _ hold).trans (ht.2 _ hopt.1)
    rw [hprice] at hle
    exact (not_lt_of_ge hle hlt).elim
  · refine ⟨q,⟨hq,?_⟩,rfl⟩
    intro t ht'
    have hc := ht.2 (insert (none,b) t) (Or.inr ⟨t,ht',rfl⟩)
    rw [attachPrice w x q b (fun h => hq.2 _ h rfl),
      attachPrice w x t b (fun h => ht'.2 _ h rfl)] at hc
    linarith

theorem expensiveGhostDrops (k : ℕ) (S : Set C) (b : C) (hb : b ∉ S) (w : R → C → ℝ) (x : C → ℝ)
    (p v : Finset (Option R × C)) (hp : best (small k S b) w x p) (hv : best (family (k+1) S) w x v)
    (hlt : amount w x v < x b + amount w x p) :
    best (family (k+1) (insert b S)) w x v ∧
    ∀ t, best (family (k+1) (insert b S)) w x t → best (family (k+1) S) w x t := by
  classical
  rw [enableOne k S b hb]
  have hopt : best (family (k+1) S ∪ (fun s => insert (none,b) s) '' small k S b) w x v := by
    refine ⟨Or.inl hv.1,?_⟩
    rintro t (ht | ⟨q,hq,rfl⟩)
    · exact hv.2 t ht
    · rw [attachPrice w x q b (fun h => hq.2 _ h rfl)]
      exact hlt.le.trans (by linarith [hp.2 q hq])
  refine ⟨hopt,?_⟩
  intro t ht
  rcases ht.1 with hold | ⟨q,hq,rfl⟩
  · exact ⟨hold,fun s hs => ht.2 s (Or.inl hs)⟩
  · have hc := ht.2 v hopt.1
    rw [attachPrice w x q b (fun h => hq.2 _ h rfl)] at hc
    linarith [hp.2 q hq]

end WastlundGhostSwitch

end

/- Source module: ComplexGhostEdge -/
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace WastlundComplexGhostEdge

/-- A board-dependent dominating factor for all enlarged matching costs in the same board. -/
theorem costDomination (z : ℂ) (p q B : ℝ) (hp : 0 ≤ p) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (hcost : p ≤ q*B) :
    ‖Complex.exp (z*(p:ℂ))‖ ≤ Real.exp ((max z.re 0*q)*B) := by
  rw [Complex.norm_exp,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  apply Real.exp_le_exp.mpr
  calc
    z.re*p ≤ max z.re 0*p := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    _ ≤ max z.re 0*(q*B) := mul_le_mul_of_nonneg_left hcost (le_max_right _ _)
    _ = _ := by ring

/-- Integrating the distinguished ghost edge directly for a complex transform parameter. -/
theorem integrateEdge (p v : ℝ) (z : ℂ) :
    (∫ x in (0:ℝ)..(v-p), z*Complex.exp (z*((p:ℂ)+(x:ℂ)))) =
      Complex.exp (z*(v:ℂ)) - Complex.exp (z*(p:ℂ)) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (z*((p:ℂ)+(y:ℂ))))
      (z*Complex.exp (z*((p:ℂ)+(x:ℂ)))) x := by
    have hc := (((hasDerivAt_id (x:ℂ)).const_add (p:ℂ)).const_mul z).cexp.comp_ofReal
    convert hc using 1 <;> simp [id] <;> ring
  have hm : Continuous (fun y : ℝ => z*Complex.exp (z*((p:ℂ)+(y:ℂ)))) := by fun_prop
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := v-p)
    (fun x _ => hd x) (hm.intervalIntegrable _ _)
  simpa using ht

end WastlundComplexGhostEdge

end

/- Source module: GhostStatistic -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostStatistic

open WastlundGhostDeletion

variable {R C : Type*} [Fintype R] [Fintype C]

abbrev Edge (R C : Type*) := Option R × C

def uniqueBest (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (s : Finset (Edge R C)) : Prop :=
  best F w x s ∧ ∀ t, best F w x t → t=s

theorem uniqueEq {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    {s t : Finset (Edge R C)} (hs : uniqueBest F w x s) (ht : uniqueBest F w x t) : s=t :=
  ht.2 s hs.1

def recorded (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) : ℂ := by
  classical
  exact ∑ s : Finset (Edge R C), if uniqueBest F w x s ∧ (ghostColumns s).card = d
    then Complex.exp (z*(amount w x s:ℂ)) else 0

theorem onWinner {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    (z : ℂ) {d : ℕ} {s : Finset (Edge R C)} (hs : uniqueBest F w x s)
    (hd : (ghostColumns s).card = d) : recorded F w x z d = Complex.exp (z*(amount w x s:ℂ)) := by
  classical
  unfold recorded
  rw [Finset.sum_eq_single s, if_pos ⟨hs,hd⟩]
  · intro t _ ht
    exact if_neg (fun h => ht (uniqueEq h.1 hs))
  · simp

theorem absent {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    (z : ℂ) (d : ℕ) (h : ¬ ∃ s, uniqueBest F w x s ∧ (ghostColumns s).card = d) :
    recorded F w x z d = 0 := by
  classical
  exact Finset.sum_eq_zero fun s _ => if_neg (fun hs => h ⟨s,hs⟩)

theorem measurableAmount (w : R → C → ℝ) (s : Finset (Edge R C)) :
    Measurable (fun x => amount w x s) := by
  classical
  apply Finset.measurable_sum
  rintro ⟨o,c⟩ _
  cases o with
  | none => exact measurable_pi_apply c
  | some r => exact measurable_const

theorem measurableBest (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (s : Finset (Edge R C)) :
    MeasurableSet {x | best F w x s} := by
  classical
  unfold best
  by_cases hs : s ∈ F
  · simp only [hs,true_and, Set.setOf_forall]
    exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurableAmount w s) (measurableAmount w t)
  · simp [hs]

theorem measurableUnique (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (s : Finset (Edge R C)) :
    MeasurableSet {x | uniqueBest F w x s} := by
  classical
  have h (t : Finset (Edge R C)) : MeasurableSet {x | best F w x t → t=s} := by
    by_cases e : t=s
    · simp [e]
    · have he : {x | best F w x t → t=s} = {x | best F w x t}ᶜ := by
        ext x
        simp [e]
      rw [he]
      exact (measurableBest F w t).compl
  change MeasurableSet ({x | best F w x s} ∩ {x | ∀ t, best F w x t → t=s})
  exact (measurableBest F w s).inter (by simp_rw [Set.setOf_forall]; exact MeasurableSet.iInter h)

theorem measurableRecorded (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (z : ℂ) (d : ℕ) :
    Measurable (fun x => recorded F w x z d) := by
  classical
  unfold recorded
  apply Finset.measurable_sum
  intro s _
  by_cases hd : (ghostColumns s).card=d
  · simp only [hd,and_true]
    apply Measurable.ite (measurableUnique F w s) _ measurable_const
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurableAmount w s)))
  · simp [hd,measurable_const]

theorem noCheap {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (B : ℝ)
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) (z : ℂ) (d : ℕ)
    (hs : (Finset.univ.filter (fun c => x c ≤ B)).card < d) : recorded F w x z d = 0 := by
  apply absent
  rintro ⟨s,hu,hd⟩
  have h := ghostCountCutoff F w x hw hx B hfeas s hu.1
  omega

theorem readOnCheap (F : Set (Finset (Edge R C))) (S : Set C)
    (w : R → C → ℝ) (x y : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c)
    (B : ℝ) (hS : {c | x c ≤ B} = S) (hxy : ∀ c ∈ S, x c=y c)
    (hfeas : ∃ t ∈ F, amount w x t ≤ B) (z : ℂ) (d : ℕ) :
    recorded F w x z d = recorded (F ∩ {t | enabled S t}) w y z d := by
  classical
  have hb := readStratum F S w x y hw hx B hS hxy hfeas
  have hu (s : Finset (Edge R C)) :
      uniqueBest F w x s ↔ uniqueBest (F ∩ {t | enabled S t}) w y s := by
    constructor
    · rintro ⟨hs,hu⟩
      exact ⟨(hb s).mp hs,fun t ht => hu t ((hb t).mpr ht)⟩
    · rintro ⟨hs,hu⟩
      exact ⟨(hb s).mpr hs,fun t ht => hu t ((hb t).mp ht)⟩
  unfold recorded
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : uniqueBest F w x s ∧ (ghostColumns s).card=d
  · have h' := (hu s).mp h.1
    rw [if_pos h,if_pos ⟨h',h.2⟩,samePrice S w x y hxy s h'.1.1.2]
  · rw [if_neg h, if_neg (fun h' => h ⟨(hu s).mpr h'.1,h'.2⟩)]

theorem dominated (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hfeas : ∃ t ∈ F, amount w x t ≤ q*B) (z : ℂ) (d : ℕ) :
    ‖recorded F w x z d‖ ≤ Real.exp ((max z.re 0 * q)*B) := by
  classical
  by_cases h : ∃ s, uniqueBest F w x s ∧ (ghostColumns s).card=d
  · obtain ⟨s,hs,hd⟩ := h
    obtain ⟨t,ht,hbound⟩ := hfeas
    rw [onWinner z hs hd]
    apply WastlundComplexGhostEdge.costDomination z _ q B _ hB hq ((hs.1.2 t ht).trans hbound)
    apply Finset.sum_nonneg
    rintro ⟨o,c⟩ _
    cases o with
    | none => exact hx c
    | some r => exact hw r c
  · rw [absent z d h,norm_zero]
    exact Real.exp_nonneg _

end WastlundGhostStatistic

end

/- Source module: GhostThreshold -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostThreshold
open WastlundGhostEdge WastlundGhostDeletion WastlundGhostStatistic WastlundGhostSwitch

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

theorem smallerLe (k : ℕ) (S : Set C) (b : C) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c,0≤w r c) (hx : ∀ c,0≤x c) (p v : Finset (Edge R C))
    (hp : best (small k S b) w x p) (hv : v∈family (k+1) S) :
    amount w x p ≤ amount w x v := by
  classical
  have hv₀ : v.Nonempty := Finset.card_pos.mp (by rw [hv.2.1]; omega)
  have pick : ∃ e∈v, ∀ f∈v, f.2=b → f=e := by
    by_cases hb : ∃ e∈v,e.2=b
    · obtain ⟨e,he,heq⟩ := hb
      exact ⟨e,he,fun f hf hfq => hv.1.col hf he (hfq.trans heq.symm)⟩
    · obtain ⟨e,he⟩ := hv₀
      exact ⟨e,he,fun f hf hfq => (hb ⟨f,hf,hfq⟩).elim⟩
  obtain ⟨e,he,hpick⟩ := pick
  let t := v.erase e
  have hsub : t ⊆ v := Finset.erase_subset _ _
  have hn : e ∉ t := Finset.notMem_erase _ _
  have ht : t ∈ small k S b :=
    ⟨⟨hv.1.mono hsub,by simp [t,Finset.card_erase_of_mem he,hv.2.1],
       fun c hc => hv.2.2 c (hsub hc)⟩,fun f hf hfb => hn ((hpick f (hsub hf) hfb) ▸ hf)⟩
  apply (hp.2 t ht).trans
  have pos (f : Edge R C) : 0 ≤ f.1.elim (x f.2) (fun r => w r f.2) := by
    rcases f with ⟨o,c⟩
    cases o with
    | none => exact hx c
    | some r => exact hw r c
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => pos f)

theorem updateUnique (F : Set (Finset (Edge R C))) (S : Set C) (b : C) (hb : b∉S)
    (hF : ∀ s∈F,enabled S s) (w : R → C → ℝ) (x : C → ℝ) (y : ℝ)
    (v : Finset (Edge R C)) (hv : uniqueBest F w x v) :
    uniqueBest F w (Function.update x b y) v := by
  classical
  have priceEq (s) (hs : s∈F) : amount w (Function.update x b y) s=amount w x s :=
    samePrice S w _ x (fun c hc => Function.update_of_ne (show c ≠ b from fun h => hb (h ▸ hc)) _ _) s (hF s hs)
  have he (s) : best F w (Function.update x b y) s ↔ best F w x s := by
    constructor
    · rintro ⟨hs,hm⟩
      exact ⟨hs,fun t ht => by simpa only [priceEq s hs,priceEq t ht] using hm t ht⟩
    · rintro ⟨hs,hm⟩
      exact ⟨hs,fun t ht => by rw [priceEq s hs,priceEq t ht]; exact hm t ht⟩
  exact ⟨(he _).mpr hv.1,fun s hs => hv.2 s ((he _).mp hs)⟩

theorem below (k : ℕ) (S : Set C) (b : C) (hb : b ∉ S) (w : R → C → ℝ) (x : C → ℝ)
    (p v : Finset (Edge R C)) (hp : uniqueBest (small k S b) w x p)
    (hv : uniqueBest (family (k+1) S) w x v) (hlt : x b + amount w x p < amount w x v) :
    uniqueBest (family (k+1) (insert b S)) w x (insert (none,b) p) := by
  have h := cheapGhostWins k S b hb w x p v hp.1 hv.1 hlt
  refine ⟨h.1,?_⟩
  intro t ht
  obtain ⟨q,hq,rfl⟩ := h.2 t ht
  rw [hp.2 q hq]

theorem above (k : ℕ) (S : Set C) (b : C) (hb : b ∉ S) (w : R → C → ℝ) (x : C → ℝ)
    (p v : Finset (Edge R C)) (hp : uniqueBest (small k S b) w x p)
    (hv : uniqueBest (family (k+1) S) w x v) (hlt : amount w x v < x b + amount w x p) :
    uniqueBest (family (k+1) (insert b S)) w x v := by
  have h := expensiveGhostDrops k S b hb w x p v hp.1 hv.1 hlt
  exact ⟨h.1,fun t ht => hv.2 t (h.2 t ht)⟩

end WastlundGhostThreshold

end

/- Source module: GhostMarkedEdge -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostMarkedEdge

open WastlundGhostDeletion WastlundGhostStatistic WastlundGhostSwitch WastlundGhostThreshold

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def marked (F : Set (Finset (Edge R C))) (b : C) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) : ℂ := by
  classical
  exact ∑ s : Finset (Edge R C), if uniqueBest F w x s ∧ (ghostColumns s).card=d ∧ (none,b)∈s then
    Complex.exp (z*(amount w x s:ℂ)) else 0

theorem atWinner (F : Set (Finset (Edge R C))) (b : C) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) (s : Finset (Edge R C)) (hs : uniqueBest F w x s) :
    marked F b w x z d =
      if (ghostColumns s).card=d ∧ (none,b)∈s then Complex.exp (z*(amount w x s:ℂ)) else 0 := by
  classical
  unfold marked
  rw [Finset.sum_eq_single s]
  · simp only [hs,true_and]
  · intro t _ ht
    exact if_neg (fun h => ht (uniqueEq h.1 hs))
  · simp

theorem afterInsert (p : Finset (Edge R C)) (b : C) :
    ghostColumns (insert (none,b) p) = insert b (ghostColumns p) := by
  classical
  ext j
  simp [ghostColumns]

theorem integrand (k : ℕ) (S : Set C) (b : C) (hb : b∉S) (w : R → C → ℝ) (x : C → ℝ)
    (p v : Finset (Edge R C)) (hp : uniqueBest (small k S b) w x p)
    (hv : uniqueBest (family (k+1) S) w x v) (z : ℂ) (t : ℝ) (d : ℕ)
    (ht : t ≠ amount w x v - amount w x p) :
    marked (family (k+1) (insert b S)) b w (Function.update x b t) z (d+1) =
      if (ghostColumns p).card=d ∧ t < amount w x v - amount w x p then Complex.exp (z*((amount w x p:ℂ)+(t:ℂ))) else 0 := by
  classical
  let y := Function.update x b t
  have he (s : Finset (Edge R C)) (hs : enabled S s) : amount w y s=amount w x s :=
    samePrice S w y x (fun c hc => Function.update_of_ne (show c ≠ b from fun h => hb (h ▸ hc)) _ _) s hs
  have ps := he p hp.1.1.1.2.2
  have vs := he v hv.1.1.2.2
  have hp' := updateUnique (small k S b) S b hb (fun s hs => hs.1.2.2) w x t p hp
  have hv' := updateUnique (family (k+1) S) S b hb (fun s hs => hs.2.2) w x t v hv
  have yb : y b=t := Function.update_self _ _ _
  have pn : (none,b) ∉ p := fun h => hp.1.1.2 _ h rfl
  have pg : b ∉ ghostColumns p := by simpa [ghostColumns] using pn
  by_cases hlt : t < amount w x v-amount w x p
  · have cost : y b + amount w y p < amount w y v := by rw [yb,ps,vs]; linarith
    have hs := below k S b hb w y p v hp' hv' cost
    rw [atWinner _ b w y z _ _ hs,afterInsert,Finset.card_insert_of_notMem pg]
    by_cases hc : (ghostColumns p).card=d
    · rw [if_pos ⟨by omega,Finset.mem_insert_self _ _⟩,if_pos ⟨hc,hlt⟩,
        attachPrice w y p b pn,yb,ps]
      congr 2
      push_cast
      ring
    · rw [if_neg (fun h => hc (by omega)),if_neg (fun h => hc h.1)]
  · have hgt : amount w x v-amount w x p < t := lt_of_le_of_ne (le_of_not_gt hlt) ht.symm
    have cost : amount w y v < y b + amount w y p := by rw [yb,ps,vs]; linarith
    have hs := above k S b hb w y p v hp' hv' cost
    rw [if_neg (fun h => hlt h.2),atWinner _ b w y z _ _ hs,if_neg]
    intro h
    exact hb (hv.1.1.2.2 b h.2)

theorem integrate (k : ℕ) (S : Set C) (b : C) (hb : b∉S) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c,0≤w r c) (hx : ∀ c,0≤x c) (p v : Finset (Edge R C))
    (hp : uniqueBest (small k S b) w x p) (hv : uniqueBest (family (k+1) S) w x v)
    (B : ℝ) (hB : amount w x v ≤ B) (z : ℂ) (d : ℕ) :
    (∫ t in (0:ℝ)..B, z*marked (family (k+1) (insert b S)) b w (Function.update x b t) z (d+1)) =
      if (ghostColumns p).card=d then Complex.exp (z*(amount w x v:ℂ)) -
            Complex.exp (z*(amount w x p:ℂ)) else 0 := by
  classical
  let δ := amount w x v-amount w x p
  let g (t : ℝ) := z*Complex.exp (z*((amount w x p:ℂ)+(t:ℂ)))
  have h₀ : 0≤δ := sub_nonneg.mpr (smallerLe k S b w x hw hx p v hp.1 hv.1.1)
  have pp : 0 ≤ amount w x p := by
    apply Finset.sum_nonneg
    rintro ⟨o,c⟩ _
    cases o with
    | none => exact hx c
    | some r => exact hw r c
  have h₁ : δ≤B := (sub_le_self _ pp).trans hB
  have hnull : ∀ᵐ t : ℝ ∂volume, t≠δ := by
    rw [ae_iff]
    simpa using (measure_singleton δ : (volume : Measure ℝ) {δ}=0)
  by_cases hc : (ghostColumns p).card=d
  · rw [if_pos hc]
    calc
      _ = ∫ t in (0:ℝ)..B, ({t : ℝ | t≤δ}.indicator g) t := by
        apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [ae_restrict_of_ae hnull] with t ht
        rw [integrand k S b hb w x p v hp hv z t d ht]
        by_cases he : t<δ
        · rw [if_pos ⟨hc,he⟩,Set.indicator_of_mem (show t ∈ {v : ℝ | v ≤ δ} from he.le)]
        · rw [if_neg (fun h => he h.2),Set.indicator_of_notMem (show t ∉ {v : ℝ | v ≤ δ} from fun h => he (lt_of_le_of_ne h ht))]
          simp
      _ = ∫ t in (0:ℝ)..δ, g t := intervalIntegral.integral_indicator (f := g) ⟨h₀,h₁⟩
      _ = _ := WastlundComplexGhostEdge.integrateEdge _ _ z
  · rw [if_neg hc]
    calc
      _ = ∫ _t in (0:ℝ)..B, (0:ℂ) := by
        apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [ae_restrict_of_ae hnull] with t ht
        rw [integrand k S b hb w x p v hp hv z t d ht,if_neg (fun h => hc h.1),mul_zero]
      _ = _ := by simp

end WastlundGhostMarkedEdge

end

/- Source module: GhostMixed -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostMixed

open WastlundGhostStatistic WastlundGhostDeletion

variable {R C : Type*} [Fintype R] [Fintype C]

def fullValue (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) :=
  ∑ d ∈ Finset.range (Fintype.card C + 1), recorded F w x z d

def mixed (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) : ℂ := recorded small w x 0 d * fullValue large w x z

theorem fullWinner (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ) (z : ℂ)
    (s : Finset (Edge R C)) (hs : uniqueBest F w x s) :
    fullValue F w x z = Complex.exp (z*(amount w x s:ℂ)) := by
  classical
  unfold fullValue
  rw [Finset.sum_eq_single (ghostColumns s).card, onWinner z hs rfl]
  · intro d _ hne
    apply absent
    rintro ⟨t,ht,hd⟩
    exact hne (hd.symm.trans (congrArg (fun q => (ghostColumns q).card) (uniqueEq ht hs)))
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)))).elim

theorem noFullWinner (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (hn : ¬∃ s, uniqueBest F w x s) : fullValue F w x z=0 := by
  classical
  exact Finset.sum_eq_zero fun d _ => absent z d (fun ⟨s,hs,_⟩ => hn ⟨s,hs⟩)

theorem mixedWinner (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (s t : Finset (Edge R C)) (hs : uniqueBest small w x s) (ht : uniqueBest large w x t) :
    mixed small large w x z (ghostColumns s).card = Complex.exp (z*(amount w x t:ℂ)) := by
  unfold mixed
  rw [onWinner 0 hs rfl, fullWinner large w x z t ht]
  simp

theorem measurableMixed (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (z : ℂ) (d : ℕ) :
    Measurable (fun x => mixed small large w x z d) := by
  classical
  apply (measurableRecorded small w 0 d).mul
  exact Finset.measurable_sum _ fun j _ => measurableRecorded large w z j

theorem mixedRead (small large : Set (Finset (Edge R C))) (S : Set C)
    (w : R → C → ℝ) (x y : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c)
    (B : ℝ) (hS : {c | x c ≤ B} = S) (hxy : ∀ c ∈ S, x c=y c)
    (hs : ∃ t ∈ small, amount w x t ≤ B) (hl : ∃ t ∈ large, amount w x t ≤ B) (z : ℂ) (d : ℕ) :
    mixed small large w x z d =
      mixed (small ∩ {t | enabled S t}) (large ∩ {t | enabled S t}) w y z d := by
  classical
  unfold mixed fullValue
  rw [readOnCheap small S w x y hw hx B hS hxy hs 0 d]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => readOnCheap large S w x y hw hx B hS hxy hl z j)

theorem mixedNoCheap [DecidableEq C] (small large : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (x : C → ℝ) (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (B : ℝ)
    (hs : ∃ t ∈ small, amount w x t ≤ B) (z : ℂ) (d : ℕ)
    (hd : (Finset.univ.filter (fun c => x c ≤ B)).card < d) : mixed small large w x z d=0 := by
  rw [mixed,noCheap hw hx B hs 0 d hd,zero_mul]

end WastlundGhostMixed

end

/- Source module: GhostColumnEdgeSlice -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnEdgeSlice
open WastlundGhostDeletion WastlundGhostStatistic WastlundGhostSwitch
open WastlundGhostMixed WastlundGhostMarkedEdge

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

theorem familyRestrict (k : ℕ) (S : Set C) :
    family (R:=R) k univ ∩ {s | enabled S s} = family k S := by
  ext s
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,fun _ _ => trivial⟩,h.2.2⟩⟩

theorem smallRestrict (k : ℕ) (S : Set C) (b : C) :
    small (R:=R) k univ b ∩ {s | enabled S s} = small k S b := by
  ext s
  exact ⟨fun h => ⟨⟨h.1.1.1,h.1.1.2.1,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2.1,fun _ _ => trivial⟩,h.2⟩,h.1.2.2⟩⟩

theorem ghostMem (s : Finset (Edge R C)) (j : C) : j∈ghostColumns s ↔ (none,j)∈s := by
  classical
  simp [ghostColumns]

theorem allUsed {S : Finset C} {s : Finset (Edge R C)}
    (hs : enabled (S : Set C) s) (hc : (ghostColumns s).card=S.card) :
    ghostColumns s = S := by
  apply Finset.eq_of_subset_of_card_le _ hc.ge
  intro j hj
  exact hs j ((ghostMem s j).mp hj)

theorem markedExact (k : ℕ) (S : Finset C) (b : C) (hb : b∈S)
    (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) :
    marked (family (R:=R) k (S : Set C)) b w x z S.card =
    recorded (family (R:=R) k (S : Set C)) w x z S.card := by
  classical
  unfold marked recorded
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with ht hu hu
  · rfl
  · exact (hu ⟨ht.1,ht.2.1⟩).elim
  · have he := allUsed hu.1.1.1.2.2 hu.2
    have hg : b ∈ ghostColumns s := he.symm ▸ hb
    exact (ht ⟨hu.1, hu.2, (ghostMem s b).mp hg⟩).elim
  · rfl

theorem smallAbsent (k : ℕ) (S : Finset C) (b : C) (hb : b∈S)
    (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) :
    recorded (small (R:=R) k (S : Set C) b) w x z S.card = 0 := by
  apply absent
  rintro ⟨s,hs,hc⟩
  have hg : b ∈ ghostColumns s := (allUsed hs.1.1.1.2.2 hc).symm ▸ hb
  exact hs.1.1.2 (none,b) ((ghostMem s b).mp hg) rfl

theorem slice (k : ℕ) (S : Finset C) (b : C) (hb : b∉S)
    (w : R → C → ℝ) (x : C → ℝ) (hw : ∀ r c,0 ≤ w r c) (hx : ∀ c,0 ≤ x c)
    (p v : Finset (Edge R C)) (hp : uniqueBest (small k (S : Set C) b) w x p)
    (hv : uniqueBest (family (k+1) (S : Set C)) w x v)
    (B : ℝ) (hB : amount w x v ≤ B) (z : ℂ) :
    (∫ t in (0:ℝ)..B, z*recorded (family (k+1) (↑(insert b S) : Set C)) w
      (Function.update x b t) z (S.card+1)) =
    mixed (small k (S : Set C) b) (family (k+1) (S : Set C)) w x z S.card -
    recorded (small k (S : Set C) b) w x z S.card := by
  classical
  have hm (t : ℝ) := markedExact (R:=R) (k+1) (insert b S) b (Finset.mem_insert_self _ _)
    w (Function.update x b t) z
  simp only [Finset.card_insert_of_notMem hb,Finset.coe_insert] at hm ⊢
  simp_rw [← hm]
  rw [integrate k (S : Set C) b hb w x hw hx p v hp hv B hB z S.card]
  by_cases hc : (ghostColumns p).card=S.card
  · rw [if_pos hc, ← hc, mixedWinner _ _ w x z p v hp hv, onWinner z hp rfl]
  · have hnone : ¬∃s, uniqueBest (small k (S : Set C) b) w x s ∧
        (ghostColumns s).card=S.card := by
      rintro ⟨s,hs,hsc⟩
      exact hc ((uniqueEq hs hp) ▸ hsc)
    rw [if_neg hc, mixed, absent 0 _ hnone, absent z _ hnone]
    simp

end WastlundGhostColumnEdgeSlice

end

/- Source module: ExponentialBoard -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundExponentialBoard

theorem productDensity {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (μ ν : Measure E) [SigmaFinite μ] [SigmaFinite ν] (f : E → ℝ)
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (f x))) :
    Measure.pi (fun _ : ι => ν) =
      (Measure.pi (fun _ : ι => μ)).withDensity
        (fun x : ι → E => ENNReal.ofReal (∏ i, f (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hfi : Integrable (fun x : ι → E => ∏ i, f (x i))
      (Measure.pi (fun i => μ.restrict (s i))) :=
    Integrable.fintype_prod (fun i => hf.restrict)
  have hnn : ∀ x : ι → E, 0 ≤ ∏ i, f (x i) :=
    fun x => Finset.prod_nonneg (fun i _ => hn (x i))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hnn)]
  rw [integral_fintype_prod_eq_prod (fun _ : ι => f)]
  have hpart (i : ι) : ν (s i) = ENNReal.ofReal (∫ x in s i, f x ∂μ) := by
    rw [hν, withDensity_apply _ (hs i)]
    exact (ofReal_integral_eq_lintegral_ofReal hf.restrict (Filter.Eventually.of_forall hn)).symm
  simp_rw [hpart]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg hn)

abbrev axis : Measure ℝ := volume.restrict (Ici 0)

theorem unitExponentialDensity :
    expMeasure 1 = axis.withDensity (fun x => ENNReal.ofReal (Real.exp (-x))) := by
  change volume.withDensity (exponentialPDF 1) = (volume.restrict (Ici (0:ℝ))).withDensity _
  rw [← withDensity_indicator measurableSet_Ici]
  congr 1
  funext x
  rw [exponentialPDF_eq]
  by_cases h : 0 ≤ x
  · simp [h, Set.mem_Ici]
  · simp [h, Set.mem_Ici]

theorem axisIntegrable : Integrable (fun x : ℝ => Real.exp (-x)) axis := by
  have h : IntegrableOn (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (Ici (0 : ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (by norm_num) 0)
  simpa [axis, IntegrableOn] using h

abbrev rowLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => expMeasure 1)

abbrev boardLaw (m n : ℕ) : Measure (Fin m → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin m => rowLaw n)

set_option maxHeartbeats 1200000 in
theorem boardDensity (m n : ℕ) :
    boardLaw m n =
     ((volume : Measure (Fin m → Fin n → ℝ)).restrict {a | ∀ i j, 0 ≤ a i j}).withDensity
       (fun a => ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, a i j)))) := by
  classical
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let b : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => axis)
  let f : (Fin n → ℝ) → ℝ := fun r => ∏ j, Real.exp (-(r j))
  have hr : rowLaw n = b.withDensity (fun r => ENNReal.ofReal (f r)) :=
    productDensity (ι := Fin n) axis (expMeasure 1) (fun x : ℝ => Real.exp (-x))
      axisIntegrable (fun x => Real.exp_nonneg _) unitExponentialDensity
  have hf : Integrable f b := Integrable.fintype_prod (fun _ : Fin n => axisIntegrable)
  have hn (r : Fin n → ℝ) : 0 ≤ f r := Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)
  have hb := productDensity (ι := Fin m) b (rowLaw n) f hf hn hr
  have he : {a : Fin m → Fin n → ℝ | ∀ i j, 0 ≤ a i j} =
      univ.pi (fun _ : Fin m => univ.pi (fun _ : Fin n => Ici (0 : ℝ))) := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ici]
  have hrow : (volume : Measure (Fin n → ℝ)).restrict
      (univ.pi fun _ : Fin n => Ici (0 : ℝ)) = b := by
    change (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict _ = _
    exact Measure.restrict_pi_pi _ _
  change Measure.pi (fun _ : Fin m => rowLaw n) = _
  rw [he]
  change _ = ((Measure.pi (fun _ : Fin m => (volume : Measure (Fin n → ℝ)))).restrict _).withDensity _
  rw [Measure.restrict_pi_pi]
  simp_rw [hrow]
  convert hb using 2
  funext a
  simp only [f, ← Real.exp_sum, Finset.sum_neg_distrib]

theorem registeredIntegral (m n : ℕ) (c : (Fin m → Fin n → ℝ) → ℝ) (z : ℂ) :
    (∫ a : Fin m → Fin n → ℝ in {a | ∀ i j, 0 ≤ a i j},
      Complex.exp (z * (c a : ℂ) - ((∑ i, ∑ j, a i j : ℝ) : ℂ))) =
    ∫ a, Complex.exp (z * (c a : ℂ)) ∂boardLaw m n := by
  rw [boardDensity]
  have hm : Measurable (fun a : Fin m → Fin n → ℝ =>
      ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, a i j)))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul,
    Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
  congr 1
  ring

end WastlundExponentialBoard

end

/- Source module: ExponentialRace -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace WastlundExponentialRace

theorem tail {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Ioi x) = ENNReal.ofReal (Real.exp (-(r*x))) := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h : (expMeasure r).real (Ioi x) = Real.exp (-(r*x)) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      ← cdf_eq_real, cdf_expMeasure_eq hr, if_pos hx]
    ring
  rw [← h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem survive {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {x : ℝ} (hx : 0 ≤ x) :
    Measure.pi (fun i => expMeasure (r i)) {v : ι → ℝ | ∀ i, x < v i} =
      ENNReal.ofReal (Real.exp (-((∑ i, r i)*x))) := by
  classical
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) :=
    isProbabilityMeasure_expMeasure (hr i)
  have hs : {v : ι → ℝ | ∀ i, x < v i} = univ.pi (fun _ : ι => Ioi x) := by
    ext v
    simp
  rw [hs, Measure.pi_pi]
  simp_rw [tail (hr _) hx]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
    Finset.sum_neg_distrib, Finset.sum_mul]

/-- Given a designated clock, its winning time measure is its rate fraction
times the law of an exponential clock with the total rate. -/
theorem winner {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 < a)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (s : Set ℝ) (hs : MeasurableSet s) :
    ((expMeasure a).prod (Measure.pi (fun i => expMeasure (r i))))
        {p : ℝ × (ι → ℝ) | p.1 ∈ s ∧ ∀ i, p.1 < p.2 i} =
      ENNReal.ofReal (a/(a+∑ i, r i)) * expMeasure (a+∑ i, r i) s := by
  classical
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) :=
    isProbabilityMeasure_expMeasure (hr i)
  let μ := Measure.pi (fun i => expMeasure (r i))
  let S : Set (ℝ × (ι → ℝ)) := {p | ∀ i, p.1 < p.2 i}
  have hS : MeasurableSet S := by
    dsimp [S]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_fst
      ((measurable_pi_apply i).comp measurable_snd)
  have hE : MeasurableSet {p : ℝ × (ι → ℝ) | p.1 ∈ s ∧ ∀ i, p.1 < p.2 i} :=
    (measurable_fst hs).inter hS
  let g : ℝ → ℝ≥0∞ := fun x => μ (Prod.mk x ⁻¹' S)
  have hg : Measurable g := measurable_measure_prodMk_left hS
  have hf : Measurable (exponentialPDF a) := by
    exact (measurable_exponentialPDFReal a).ennreal_ofReal
  have htotal : 0 < a + ∑ i, r i := add_pos_of_pos_of_nonneg ha
    (Finset.sum_nonneg fun i _ => (hr i).le)
  have hh (x : ℝ) : exponentialPDF a x * g x =
      ENNReal.ofReal (a/(a+∑ i, r i)) * exponentialPDF (a+∑ i, r i) x := by
    by_cases hx : 0 ≤ x
    · have hgx : g x = _ := survive r hr hx
      rw [hgx, exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.exp_nonneg _)),
        ← ENNReal.ofReal_mul (div_nonneg ha.le htotal.le)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      have he : -(a*x) + -((∑ i, r i)*x) = -((a+∑ i, r i)*x) := by ring
      rw [he, ← mul_assoc, div_mul_cancel₀ _ htotal.ne']
    · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]
  rw [Measure.prod_apply hE]
  calc
    _ = ∫⁻ x, s.indicator g x ∂expMeasure a := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ s
      · simp [hx, g, μ, S, Set.preimage]
      · simp [hx, Set.preimage]
    _ = ∫⁻ x in s, g x ∂expMeasure a := lintegral_indicator hs _
    _ = ∫⁻ x in s, exponentialPDF a x * g x := by
      change (∫⁻ x in s, g x ∂volume.withDensity (exponentialPDF a)) = _
      exact setLIntegral_withDensity_eq_lintegral_mul₀ hf.aemeasurable hg.aemeasurable hs
    _ = ∫⁻ x in s, ENNReal.ofReal (a/(a+∑ i, r i)) * exponentialPDF (a+∑ i, r i) x :=
      lintegral_congr hh
    _ = _ := by
      rw [lintegral_const_mul']
      change _ = _ * volume.withDensity (exponentialPDF (a+∑ i, r i)) s
      rw [withDensity_apply _ hs]
      all_goals exact ENNReal.ofReal_ne_top

end WastlundExponentialRace

end

/- Source module: GhostVolume -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostVolume

/-- Scaled density on a stratum with exactly the displayed cheap coordinates.
The other `outside` exponential clocks exceeded the cutoff. -/
def weight {ι : Type*} [Fintype ι] (h B : ℝ) (outside : ℕ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(h * ((∑ i, x i) + outside * B)))

abbrev cube (ι : Type*) (B : ℝ) : Set (ι → ℝ) :=
  Icc (fun _ => 0) (fun _ => B)

theorem weight_error {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (outside : ℕ) {x : ι → ℝ} (hx : x ∈ cube ι B) :
    |weight h B outside x - 1| ≤ h * ((Fintype.card ι : ℝ) + outside) * B := by
  classical
  have hlo : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx.1 i
  have hhi : ∑ i, x i ≤ (Fintype.card ι : ℝ) * B := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      (fun i _ => hx.2 i))
  have hpos : 0 ≤ h * ((∑ i, x i) + outside * B) := by positivity
  have hexp := Real.add_one_le_exp (-(h * ((∑ i, x i) + outside * B)))
  have hup := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)
  unfold weight
  rw [abs_of_nonpos (sub_nonpos.mpr hup)]
  calc
    _ ≤ h * ((∑ i, x i) + outside * B) := by linarith
    _ ≤ h * (((Fintype.card ι : ℝ) * B) + outside * B) :=
      mul_le_mul_of_nonneg_left (add_le_add hhi (le_refl _)) hh
    _ = _ := by ring

/-- Bochner error integral on one fixed stratum; valid for complex-valued
statistics, including the empty stratum. -/
theorem stratum_error {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (outside : ℕ) (Y : (ι → ℝ) → ℂ) (hY : ∀ x ∈ cube ι B, ‖Y x‖ ≤ 1) :
    ‖∫ x in cube ι B, (weight h B outside x - 1) • Y x‖ ≤
      h * ((Fintype.card ι : ℝ) + outside) * B ^ (Fintype.card ι + 1) := by
  classical
  have hvol : (volume : Measure (ι → ℝ)).real (cube ι B) = B ^ Fintype.card ι := by
    change (volume (Icc (fun _ : ι => (0 : ℝ)) (fun _ => B))).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun _ => hB)]
    simp
  have hfin : (volume : Measure (ι → ℝ)) (cube ι B) < ⊤ :=
    isCompact_Icc.measure_lt_top
  calc
    _ ≤ (h * ((Fintype.card ι : ℝ) + outside) * B) * volume.real (cube ι B) := by
      apply norm_setIntegral_le_of_norm_le_const hfin
      intro x hx
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hY x hx) (abs_nonneg _)).trans
        (by simpa using weight_error hh hB outside hx)
    _ = _ := by rw [hvol, pow_succ]; ring

/-- The probability of one cheap clock is at most rate times cutoff. -/
theorem cheap_axis {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) :
    (expMeasure h).real (Iic B) ≤ h * B := by
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  rw [← cdf_eq_real, cdf_expMeasure_eq hh, if_pos hB]
  linarith [Real.add_one_le_exp (-(h*B))]

/-- A chosen set of independent clocks must all be cheap. -/
theorem cheap_subset {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (S : Finset ι) :
    (Measure.pi (fun _ : ι => expMeasure h)).real ((S : Set ι).pi fun _ => Iic B) ≤
      (h*B) ^ S.card := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  rw [measureReal_def, Measure.pi_pi_finset]
  simp only [Finset.prod_const, ENNReal.toReal_pow]
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg
  exact cheap_axis hh hB

/-- Union over exact-size witnesses. Taking `r=d+1` controls the omitted
strata without requiring disjointness; taking `r>card ι` gives zero. -/
theorem many_cheap {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (r : ℕ) :
    (Measure.pi (fun _ : ι => expMeasure h)).real
      (⋃ S ∈ (Finset.univ : Finset ι).powersetCard r, (S : Set ι).pi fun _ => Iic B) ≤
      (Nat.choose (Fintype.card ι) r : ℝ) * (h*B)^r := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset ι).powersetCard r,
      (Measure.pi (fun _ : ι => expMeasure h)).real ((S : Set ι).pi fun _ => Iic B) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ (Finset.univ : Finset ι).powersetCard r, (h*B)^r := by
      apply Finset.sum_le_sum
      intro S hS
      simpa only [(Finset.mem_powersetCard.mp hS).2] using cheap_subset hh hB S
    _ = _ := by simp [Finset.card_powersetCard]

end WastlundGhostVolume

end

/- Source module: GhostDisintegration -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostDisintegration

open WastlundGhostVolume

abbrev law (ι : Type*) [Fintype ι] (h : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ => expMeasure h

/-- On a bounded nonnegative interval, the cheap one-clock restriction has
its actual exponential density, with no nonnegativity indicator left. -/
theorem axisDensity (h B : ℝ) :
    (expMeasure h).restrict (Icc 0 B) =
      (volume.restrict (Icc 0 B)).withDensity
        (fun x : ℝ => ENNReal.ofReal (h * Real.exp (-(h*x)))) := by
  change (volume.withDensity (exponentialPDF h)).restrict _ = _
  rw [restrict_withDensity measurableSet_Icc]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
  exact exponentialPDF_of_nonneg hx.1

theorem cubeDensity {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h) (B : ℝ) :
    (law ι h).restrict (cube ι B) =
      ((volume : Measure (ι → ℝ)).restrict (cube ι B)).withDensity
        (fun x : ι → ℝ => ENNReal.ofReal
          (h^(Fintype.card ι) * Real.exp (-(h * (∑ i, x i))))) := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  let f : ℝ → ℝ := fun x => h * Real.exp (-(h*x))
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hi : Integrable f (volume.restrict (Icc 0 B)) :=
    ContinuousOn.integrableOn_compact isCompact_Icc hc.continuousOn
  have hn : ∀ x, 0 ≤ f x := fun x => mul_nonneg hh.le (Real.exp_nonneg _)
  have hp := WastlundExponentialBoard.productDensity (ι := ι)
    (volume.restrict (Icc 0 B)) ((expMeasure h).restrict (Icc 0 B)) f hi hn (axisDensity h B)
  have he : cube ι B = univ.pi (fun _ : ι => Icc (0:ℝ) B) := by
    ext x
    change ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ B) ↔ _
    simp only [mem_pi, mem_univ, forall_true_left, mem_Icc]
    exact ⟨fun a i => ⟨a.1 i, a.2 i⟩, fun a => ⟨fun i => (a i).1, fun i => (a i).2⟩⟩
  rw [he]
  change (Measure.pi (fun _ : ι => expMeasure h)).restrict _ =
    ((Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict _).withDensity _
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi, hp]
  congr 1
  funext x
  unfold f
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum]

theorem cubeIntegral {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 < h) (B : ℝ)
    (Y : (ι → ℝ) → ℂ) :
    (∫ x in cube ι B, Y x ∂law ι h) =
      h^Fintype.card ι • ∫ x in cube ι B, Real.exp (-(h * (∑ i, x i))) • Y x := by
  rw [cubeDensity hh]
  have hm : Measurable (fun x : ι → ℝ => ENNReal.ofReal
      (h^Fintype.card ι * Real.exp (-(h * (∑ i, x i))))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (ENNReal.ofReal (h^Fintype.card ι * Real.exp (-(h * ∑ i, x i)))).toReal • Y x =
    h^Fintype.card ι • (Real.exp (-(h * ∑ i, x i)) • Y x)
  rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hh.le _) (Real.exp_nonneg _)), smul_smul]

/-- Coordinate split: cheap clocks fill the cube, clocks in the complement
all survived B. The statistic only reads the cheap coordinates on this event. -/
theorem splitStratum {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (p : ι → Prop) [DecidablePred p] (Y : (Subtype p → ℝ) → ℂ) :
    (∫ x in (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p) ⁻¹'
        (cube (Subtype p) B ×ˢ {v : {i // ¬p i} → ℝ | ∀ i, B < v i}),
      Y (fun i => x i) ∂law ι h) =
    h^(Fintype.card (Subtype p)) •
      ∫ x in cube (Subtype p) B, weight h B (Fintype.card {i // ¬p i}) x • Y x := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  let T := {v : {i // ¬p i} → ℝ | ∀ i, B < v i}
  let m₁ := law (Subtype p) h
  let m₂ := law {i // ¬p i} h
  let C := cube (Subtype p) B
  let t : ℝ := Real.exp (-(((Fintype.card {i // ¬p i} : ℕ) : ℝ)*h*B))
  have hm : MeasurePreserving e (law ι h) (m₁.prod m₂) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι => expMeasure h) p
  have ht : (m₂.restrict T).real univ = t := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    have hs := WastlundExponentialRace.survive (fun _ : {i // ¬p i} => h) (fun _ => hh) hB
    change ((law {i // ¬p i} h) T).toReal = _
    change (law {i // ¬p i} h) T = _ at hs
    rw [hs, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    simp [t]
  calc
    _ = ∫ q in C ×ˢ T, Y q.1 ∂m₁.prod m₂ :=
      hm.setIntegral_preimage_emb e.measurableEmbedding (fun q => Y q.1) _
    _ = t • ∫ x in C, Y x ∂m₁ := by
      rw [← Measure.prod_restrict, integral_fun_fst, ht]
    _ = _ := by
      change t • (∫ x in cube (Subtype p) B, Y x ∂law (Subtype p) h) = _
      rw [cubeIntegral hh, ← integral_smul, ← integral_smul, ← integral_smul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      simp only [smul_smul]
      congr 1
      unfold weight t
      rw [show -(h * ((∑ i, x i) + (Fintype.card {i // ¬p i} : ℝ) * B)) =
        -((Fintype.card {i // ¬p i} : ℝ) * h * B) + -(h * ∑ i, x i) by ring,
        Real.exp_add]
      ring

end WastlundGhostDisintegration

end

/- Source module: GhostColumnMeasure -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostColumnMeasure
open WastlundGhostVolume WastlundExponentialBoard

variable {I J : Type*} [Fintype I] [Fintype J]

abbrev coord (e : I ≃ J) : (I → ℝ) ≃ᵐ (J → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e

theorem evalCoord (e : I ≃ J) (v : I → ℝ) (i : I) : coord e v (e i) = v i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ) e v i

theorem cubePreserving (e : I ≃ J) (B : ℝ) :
    MeasurePreserving (coord e) ((volume : Measure (I → ℝ)).restrict (cube I B))
      ((volume : Measure (J → ℝ)).restrict (cube J B)) := by
  have hm := volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) e
  have hp : (coord e) ⁻¹' cube J B = cube I B := by
    ext v
    constructor
    · rintro ⟨h0,hB⟩
      exact ⟨fun i => by simpa only [evalCoord] using h0 (e i),
        fun i => by simpa only [evalCoord] using hB (e i)⟩
    · rintro ⟨h0,hB⟩
      constructor
      · intro j
        obtain ⟨i,rfl⟩ := e.surjective j
        simpa only [evalCoord] using h0 i
      · intro j
        obtain ⟨i,rfl⟩ := e.surjective j
        simpa only [evalCoord] using hB i
  rw [← hp]
  exact hm.restrict_preimage measurableSet_Icc

theorem cubeReindex (e : I ≃ J) (B : ℝ) (F : (J → ℝ) → ℂ) :
    (∫ v in cube J B, F v) = ∫ v in cube I B, F (coord e v) := by
  have h := (cubePreserving e B).map_eq
  rw [← h, integral_map_equiv]

theorem rowPreserving (n : ℕ) (e : Fin n ≃ Fin n) :
    MeasurePreserving (coord e) (rowLaw n) (rowLaw n) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  exact measurePreserving_piCongrLeft (fun _ : Fin n => expMeasure (1:ℝ)) e

theorem boardPreserving (m n : ℕ) (e : Fin n ≃ Fin n) :
    MeasurePreserving (fun a : Fin m → Fin n → ℝ => fun r => coord e (a r))
      (boardLaw m n) (boardLaw m n) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  exact measurePreserving_pi (fun _ : Fin m => rowLaw n) (fun _ : Fin m => rowLaw n)
    (fun _ => rowPreserving n e)

end WastlundGhostColumnMeasure

end

/- Source module: GhostAggregate -/
noncomputable section

open scoped BigOperators

namespace WastlundGhostAggregate

/-- Scaling the unscaled rare contribution consumes exactly `d` powers of `h`. -/
theorem scaled_rare_error {h B : ℝ} (hh : 0 < h) (n d : ℕ) (rare : ℂ)
    (hrare : ‖rare‖ ≤ (n.choose (d + 1) : ℝ) * (h * B) ^ (d + 1)) :
    ‖(h ^ d)⁻¹ • rare‖ ≤ h * B ^ (d + 1) * (n.choose (d + 1) : ℝ) := by
  have hp : 0 < h ^ d := pow_pos hh d
  have hi : 0 ≤ (h ^ d)⁻¹ := (inv_pos.mpr hp).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
  calc
    _ ≤ (h ^ d)⁻¹ * ((n.choose (d + 1) : ℝ) * (h * B) ^ (d + 1)) :=
      mul_le_mul_of_nonneg_left hrare hi
    _ = _ := by
      rw [mul_pow, pow_succ h d]
      field_simp [hp.ne'] <;> ring

/-- The exact-size strata on a finite board contribute one error per subset. -/
theorem stratum_sum_error {ι : Type*} (board : Finset ι) (d : ℕ)
    (error : Finset ι → ℂ) (bound : ℝ)
    (herror : ∀ S ∈ board.powersetCard d, ‖error S‖ ≤ bound) :
    ‖∑ S ∈ board.powersetCard d, error S‖ ≤ (board.card.choose d : ℝ) * bound := by
  classical
  calc
    _ ≤ ∑ S ∈ board.powersetCard d, ‖error S‖ := norm_sum_le _ _
    _ ≤ ∑ _S ∈ board.powersetCard d, bound := Finset.sum_le_sum herror
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- Aggregate the unscaled complex contributions from all exact-size strata
and the unscaled remainder. The same formula includes `d = 0` and `d = board.card`. -/
theorem scaled_total_error {ι : Type*} (board : Finset ι) (d : ℕ) {h B : ℝ}
    (hh : 0 < h) (current limit : Finset ι → ℂ) (rare : ℂ)
    (hstratum : ∀ S ∈ board.powersetCard d,
      ‖(h ^ d)⁻¹ • current S - limit S‖ ≤ h * (board.card : ℝ) * B ^ (d + 1))
    (hrare : ‖rare‖ ≤ (board.card.choose (d + 1) : ℝ) * (h * B) ^ (d + 1)) :
    ‖(h ^ d)⁻¹ • ((∑ S ∈ board.powersetCard d, current S) + rare) -
        ∑ S ∈ board.powersetCard d, limit S‖ ≤
      h * B ^ (d + 1) * ((board.card : ℝ) * (board.card.choose d : ℝ) +
        (board.card.choose (d + 1) : ℝ)) := by
  classical
  have heq : (h ^ d)⁻¹ • ((∑ S ∈ board.powersetCard d, current S) + rare) -
      (∑ S ∈ board.powersetCard d, limit S) =
      (∑ S ∈ board.powersetCard d, ((h ^ d)⁻¹ • current S - limit S)) +
        (h ^ d)⁻¹ • rare := by
    rw [smul_add, Finset.smul_sum, Finset.sum_sub_distrib]
    abel
  rw [heq]
  calc
    _ ≤ ‖∑ S ∈ board.powersetCard d, ((h ^ d)⁻¹ • current S - limit S)‖ +
        ‖(h ^ d)⁻¹ • rare‖ := norm_add_le _ _
    _ ≤ (board.card.choose d : ℝ) * (h * (board.card : ℝ) * B ^ (d + 1)) +
        h * B ^ (d + 1) * (board.card.choose (d + 1) : ℝ) :=
      add_le_add (stratum_sum_error board d _ _ hstratum)
        (scaled_rare_error hh board.card d rare hrare)
    _ = _ := by ring

end WastlundGhostAggregate

end

/- Source module: GhostPartition -/
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostPartition

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- The exact cheap set is a finite-valued observation with discrete target. -/
abbrev MeasurableClassifier (φ : X → Finset ι) : Prop :=
  @Measurable X (Finset ι) _ ⊤ φ

/-- Separate all exact strata with d cheap labels from the event with at
least d+1 such labels. A statistic vanishing below d has no other term. -/
theorem partition (μ : Measure X) (φ : X → Finset ι)
    (hφ : MeasurableClassifier φ) (d : ℕ) (Y : X → ℂ)
    (hY : Integrable Y μ) (hsmall : ∀ x, (φ x).card < d → Y x = 0) :
    (∫ x, Y x ∂μ) =
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard d,
        ∫ x in {x | φ x = S}, Y x ∂μ) +
      ∫ x in {x | d + 1 ≤ (φ x).card}, Y x ∂μ := by
  classical
  let fiber (S : Finset ι) : Set X := {x | φ x = S}
  let large : Set X := {x | d + 1 ≤ (φ x).card}
  let strata := (Finset.univ : Finset ι).powersetCard d
  have hf (S : Finset ι) : MeasurableSet (fiber S) :=
    @hφ ({S} : Set (Finset ι)) trivial
  have hl : MeasurableSet large :=
    @hφ {S : Finset ι | d + 1 ≤ S.card} trivial
  have hi (S : Finset ι) : Integrable ((fiber S).indicator Y) μ :=
    hY.indicator (hf S)
  have sum_integral (t : Finset (Finset ι)) :
      Integrable (fun x => ∑ S ∈ t, (fiber S).indicator Y x) μ ∧
      (∫ x, ∑ S ∈ t, (fiber S).indicator Y x ∂μ) =
        ∑ S ∈ t, ∫ x in fiber S, Y x ∂μ := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert S t hS ih =>
      simp only [Finset.sum_insert hS]
      refine ⟨(hi S).add ih.1, ?_⟩
      rw [integral_add (hi S) ih.1, integral_indicator (hf S), ih.2]
  have split (x : X) :
      (∑ S ∈ strata, (fiber S).indicator Y x) + large.indicator Y x = Y x := by
    by_cases heq : (φ x).card = d
    · have hmem : φ x ∈ strata := Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, heq⟩
      have hlarge : x ∉ large := by
        change ¬ d + 1 ≤ (φ x).card
        omega
      rw [Finset.sum_eq_single_of_mem (φ x) hmem]
      · simp [fiber, hlarge]
      · intro S _ hne
        have hout : x ∉ fiber S := Ne.symm hne
        simp [hout]
    · have hz : (∑ S ∈ strata, (fiber S).indicator Y x) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hc : S.card = d := (Finset.mem_powersetCard.mp hS).2
        have hout : x ∉ fiber S := fun h => heq ((congrArg Finset.card h).trans hc)
        simp [hout]
      rw [hz, zero_add]
      by_cases hlo : (φ x).card < d
      · have hlarge : x ∉ large := by
          change ¬ d + 1 ≤ (φ x).card
          omega
        simp [hlarge, hsmall x hlo]
      · have hlarge : x ∈ large := by
          change d + 1 ≤ (φ x).card
          omega
        simp [hlarge]
  calc
    (∫ x, Y x ∂μ) =
        ∫ x, (∑ S ∈ strata, (fiber S).indicator Y x) + large.indicator Y x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => (split x).symm)
    _ = _ := by
      rw [integral_add (sum_integral strata).1 (hY.indicator hl),
        (sum_integral strata).2, integral_indicator hl]

/-- For a bounded statistic the omitted term is at most the probability of
the event with at least d+1 cheap labels. This also holds for finite measures. -/
theorem remainder_norm_le (μ : Measure X) [IsFiniteMeasure μ]
    (φ : X → Finset ι) (d : ℕ) (Y : X → ℂ) (hY : ∀ x, ‖Y x‖ ≤ 1) :
    ‖∫ x in {x | d + 1 ≤ (φ x).card}, Y x ∂μ‖ ≤
      μ.real {x | d + 1 ≤ (φ x).card} := by
  calc
    _ ≤ 1 * μ.real {x | d + 1 ≤ (φ x).card} := by
      apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      intro x _
      exact hY x
    _ = _ := one_mul _

end WastlundGhostPartition

end

/- Source module: GhostClassifier -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open WastlundGhostDisintegration WastlundGhostVolume
open scoped BigOperators ENNReal

namespace WastlundGhostClassifier

variable {ι : Type*} [Fintype ι]

/-- The cheap clocks on a board with cutoff B. -/
def cheap (B : ℝ) (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => x i ≤ B

@[simp] theorem mem_cheap (B : ℝ) (x : ι → ℝ) (i : ι) :
    i ∈ cheap B x ↔ x i ≤ B := by
  classical
  simp [cheap]

theorem measurable_cheap (B : ℝ) :
    WastlundGhostPartition.MeasurableClassifier (cheap (ι := ι) B) := by
  classical
  have hf (S : Finset ι) : MeasurableSet {x : ι → ℝ | cheap B x = S} := by
    have he : {x : ι → ℝ | cheap B x = S} =
        {x | ∀ i, (x i ≤ B ↔ i ∈ S)} := by
      ext x
      constructor
      · intro h i
        change cheap B x = S at h
        rw [← mem_cheap B x i, h]
      · intro h
        apply Finset.ext
        intro i
        exact (mem_cheap B x i).trans (h i)
    rw [he]
    simp_rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    by_cases h : i ∈ S
    · simpa [h] using (measurableSet_le (measurable_pi_apply i) measurable_const :
          MeasurableSet {x : ι → ℝ | x i ≤ B})
    · simpa [h, not_le] using (measurableSet_lt measurable_const (measurable_pi_apply i) :
          MeasurableSet {x : ι → ℝ | B < x i})
  intro T _
  have he : cheap B ⁻¹' T = ⋃ S : T, {x : ι → ℝ | cheap B x = S.val} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨cheap B x, hx⟩, rfl⟩
    · intro hx
      obtain ⟨S, hS⟩ := mem_iUnion.mp hx
      change cheap B x = S.val at hS
      change cheap B x ∈ T
      rw [hS]
      exact S.property
  rw [he]
  exact MeasurableSet.iUnion fun S => hf S.val

theorem ae_nonneg {h : ℝ} (hh : 0 < h) :
    ∀ᵐ x ∂law ι h, ∀ i, 0 ≤ x i := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  let A := {x : ι → ℝ | ∀ i, 0 < x i}
  have hA : MeasurableSet A := by
    dsimp [A]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hm : law ι h A = 1 := by
    simpa [A, law] using
      WastlundExponentialRace.survive (fun _ : ι => h) (fun _ => hh) (le_refl (0 : ℝ))
  have ha : ∀ᵐ x ∂law ι h, x ∈ A := by
    rw [ae_iff]
    change law ι h Aᶜ = 0
    rw [measure_compl hA (measure_ne_top _ _), hm, measure_univ, tsub_self]
  exact ha.mono fun _ hx i => (hx i).le

/-- A large cheap set contains an exact-size witness in the union used by
the finite union bound. This deterministic identity includes r=0. -/
theorem rare_event_eq (B : ℝ) (r : ℕ) :
    {x : ι → ℝ | r ≤ (cheap B x).card} =
      ⋃ S ∈ (Finset.univ : Finset ι).powersetCard r, (S : Set ι).pi fun _ => Iic B := by
  classical
  ext x
  constructor
  · intro hx
    change r ≤ (cheap B x).card at hx
    obtain ⟨S, hsub, hc⟩ := Finset.exists_subset_card_eq hx
    refine mem_iUnion.mpr ⟨S, mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hc⟩, ?_⟩⟩
    intro i hi
    exact (mem_cheap B x i).mp (hsub hi)
  · intro hx
    obtain ⟨S, hS⟩ := mem_iUnion.mp hx
    obtain ⟨hc, hp⟩ := mem_iUnion.mp hS
    have hsub : S ⊆ cheap B x := fun i hi => (mem_cheap B x i).mpr (hp i hi)
    change r ≤ (cheap B x).card
    rw [← (Finset.mem_powersetCard.mp hc).2]
    exact Finset.card_le_card hsub

/-- On the almost-sure nonnegative board the classifier fiber has exactly
the product-domain description used by the coordinate disintegration. -/
theorem fiber_ae_eq_split [DecidableEq ι] {h : ℝ} (hh : 0 < h) (B : ℝ) (S : Finset ι) :
    {x : ι → ℝ | cheap B x = S} =ᵐ[law ι h]
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ∈ S)) ⁻¹'
        (cube (↥S) B ×ˢ {v : {i // i ∉ S} → ℝ | ∀ i, B < v i}) := by
  filter_upwards [ae_nonneg (ι := ι) hh] with x hx
  try apply propext
  change cheap B x = S ↔
    ((∀ i : ↥S, 0 ≤ x i) ∧ ∀ i : ↥S, x i ≤ B) ∧
      ∀ i : {i // i ∉ S}, B < x i
  constructor
  · intro he
    refine ⟨⟨fun i => hx i, ?_⟩, ?_⟩
    · intro i
      apply (mem_cheap B x (i : ι)).mp
      rw [he]
      exact i.property
    · intro i
      apply lt_of_not_ge
      intro hle
      have hsub : cheap B x ⊆ S := he.le
      exact i.property (hsub ((mem_cheap B x (i : ι)).mpr hle))
  · rintro ⟨⟨_, hin⟩, hout⟩
    apply Finset.ext
    intro i
    rw [mem_cheap]
    constructor
    · intro hle
      by_contra hi
      exact (not_lt_of_ge hle) (hout ⟨i, hi⟩)
    · intro hi
      exact hin ⟨i, hi⟩

end WastlundGhostClassifier

end

/- Source module: GhostLimit -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostLimit

open WastlundGhostVolume WastlundGhostDisintegration
open WastlundGhostPartition WastlundGhostClassifier WastlundGhostAggregate

/-- Integral difference form of the pointwise stratum estimate. -/
theorem weightedError {ι : Type*} [Fintype ι] {h B : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B)
    (outside : ℕ) (F : (ι → ℝ) → ℂ) (hF : Measurable F)
    (hb : ∀ x ∈ cube ι B, ‖F x‖ ≤ 1) :
    ‖(∫ x in cube ι B, weight h B outside x • F x) - (∫ x in cube ι B, F x)‖ ≤
      h * ((Fintype.card ι : ℝ) + outside) * B ^ (Fintype.card ι + 1) := by
  classical
  let μ := (volume : Measure (ι → ℝ)).restrict (cube ι B)
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (cube ι B)) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hm : ∀ᵐ x ∂μ, x ∈ cube ι B := ae_restrict_mem measurableSet_Icc
  have hi : Integrable F μ := (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    (hm.mono fun x hx => hb x hx)
  have hw : Measurable (weight (ι := ι) h B outside) := by unfold weight; fun_prop
  have hwi : Integrable ((weight h B outside) • F) μ := hi.bdd_smul 1 hw.aestronglyMeasurable (by
    filter_upwards [hm] with x hx
    rw [Real.norm_eq_abs, weight, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    apply neg_nonpos.mpr
    exact mul_nonneg hh (add_nonneg (Finset.sum_nonneg fun i _ => hx.1 i)
      (mul_nonneg (Nat.cast_nonneg _) hB)))
  change ‖(∫ x : ι → ℝ, ((weight (ι := ι) h B outside) • F) x ∂μ) - (∫ x, F x ∂μ)‖ ≤ _
  rw [← integral_sub hwi hi]
  change ‖∫ x in cube ι B, weight (ι := ι) h B outside x • F x - F x‖ ≤ _
  simpa only [sub_smul, one_smul] using stratum_error hh hB outside F hb

/- Quantitative small-rate expansion on the actual iid exponential ghost
board. The conditions say that the observable vanishes below degree d and
reads only the enabled coordinates on each exact-size stratum. -/
set_option maxHeartbeats 3000000 in
theorem expansion {ι : Type*} [Fintype ι] [DecidableEq ι] {h B : ℝ} (hh : 0 < h)
    (hB : 0 ≤ B) (d : ℕ) (Y : (ι → ℝ) → ℂ) (hY : Measurable Y)
    (hb : ∀ x, ‖Y x‖ ≤ 1)
    (F : (S : Finset ι) → (S → ℝ) → ℂ)
    (hF : ∀ S, Measurable (F S)) (hbF : ∀ (S : Finset ι) x, x ∈ cube S B → ‖F S x‖ ≤ 1)
    (hsmall : ∀ x, (cheap B x).card < d → Y x = 0)
    (hread : ∀ (S : Finset ι), S.card = d → ∀ x, cheap B x = S →
      Y x = F S (fun i => x i)) :
    ‖(h ^ d)⁻¹ • (∫ x, Y x ∂law ι h) -
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, ∫ x in cube S B, F S x‖ ≤
      h * B ^ (d + 1) * ((Fintype.card ι : ℝ) * ((Fintype.card ι).choose d : ℝ) +
        ((Fintype.card ι).choose (d + 1) : ℝ)) := by
  classical
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  let μ := law ι h
  let φ := cheap (ι := ι) B
  let R := {x | d+1 ≤ (φ x).card}
  let current (S : Finset ι) := ∫ x in {x | φ x = S}, Y x ∂μ
  let limit (S : Finset ι) := ∫ x in cube S B, F S x
  have hf : MeasurableClassifier φ := measurable_cheap B
  have hi : Integrable Y μ := (integrable_const (1:ℝ)).mono' hY.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  have hpartition := partition μ φ hf d Y hi hsmall
  have hrare : ‖∫ x in R, Y x ∂μ‖ ≤
      ((Fintype.card ι).choose (d+1) : ℝ) * (h*B)^(d+1) := by
    apply (remainder_norm_le μ φ d Y hb).trans
    change (law ι h).real {x | d+1 ≤ (cheap B x).card} ≤ _
    rw [rare_event_eq]
    exact many_cheap hh hB (d+1)
  have hs (S : Finset ι) (hd : S.card = d) :
      ‖(h ^ d)⁻¹ • current S - limit S‖ ≤ h * (Fintype.card ι : ℝ) * B ^ (d + 1) := by
    have hm : MeasurableSet {x | φ x = S} := @hf ({S} : Set (Finset ι)) trivial
    have hcur : current S = h^Fintype.card S • ∫ x in cube S B,
        weight h B (Fintype.card {i // i ∉ S}) x • F S x := by
      calc
        _ = ∫ x in {x | φ x = S}, F S (fun i => x i) ∂μ :=
          setIntegral_congr_fun hm (fun x hx => hread S hd x hx)
        _ = _ := by
          have hv := (setIntegral_congr_set (f := fun x : ι → ℝ => F S (fun i => x i))
            (fiber_ae_eq_split hh B S)).trans (splitStratum hh hB (fun i => i ∈ S) (F S))
          convert! hv using 1 <;> congr! 12 <;> exact Subsingleton.elim _ _
    have hcard : Fintype.card S = d := (Fintype.card_coe S).trans hd
    have hadd : Fintype.card S + Fintype.card {i // i ∉ S} = Fintype.card ι := by
      rw [Fintype.card_subtype_compl]
      have hle : Fintype.card S ≤ Fintype.card ι := Fintype.card_le_of_injective
        (fun x : S => (x : ι)) Subtype.val_injective
      omega
    have hadd' : (Fintype.card S : ℝ) + (Fintype.card {i // i ∉ S} : ℝ) =
        (Fintype.card ι : ℝ) := by exact_mod_cast hadd
    rw [hcur, hcard, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hh.ne'), one_smul]
    have hdadd : (d : ℝ) + (Fintype.card {i // i ∉ S} : ℝ) = (Fintype.card ι : ℝ) := by
      simpa only [hcard] using hadd'
    simpa only [hcard, hdadd, limit] using
      weightedError hh.le hB (Fintype.card {i // i ∉ S}) (F S) (hF S) (hbF S)
  change ‖(h ^ d)⁻¹ • (∫ x, Y x ∂μ) - ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, limit S‖ ≤ _
  rw [hpartition]
  apply scaled_total_error Finset.univ d hh current limit (∫ x in R, Y x ∂μ)
  · intro S hS
    simpa using hs S (Finset.mem_powersetCard.mp hS).2
  · simpa using hrare

end WastlundGhostLimit

end

/- Source module: GhostStatisticLimit -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostStatisticLimit

open WastlundGhostStatistic WastlundGhostDeletion WastlundGhostVolume
open WastlundGhostClassifier WastlundGhostDisintegration

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]

def fill (S : Finset C) (B : ℝ) (v : S → ℝ) (c : C) : ℝ :=
  if h : c ∈ S then v ⟨c,h⟩ else B+1

def readValue (F : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (z : ℂ) (d : ℕ) (D : ℝ) (x : C → ℝ) : ℂ := by
  classical
  exact if ∀ c, 0 ≤ x c then D⁻¹ • recorded F w x z d else 0

theorem measurableRead (F : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (z : ℂ) (d : ℕ) (D : ℝ) : Measurable (readValue F w z d D) := by
  classical
  have hn : MeasurableSet {x : C → ℝ | ∀ c, 0 ≤ x c} := by
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun c => measurableSet_le measurable_const (measurable_pi_apply c)
  have hr : Measurable (fun x => D⁻¹ • recorded F w x z d) :=
    (continuous_const_smul (D⁻¹)).measurable.comp (measurableRecorded F w z d)
  exact Measurable.ite hn hr measurable_const

theorem measurableFill (S : Finset C) (B : ℝ) : Measurable (fill S B) := by
  classical
  apply measurable_pi_iff.mpr
  intro c
  by_cases h : c ∈ S
  · simpa [fill,h] using (measurable_pi_apply (⟨c,h⟩ : S))
  · simp [fill,h,measurable_const]

/-- A fixed all-ordinary competitor remains allowed at every stratum and
has unchanged cost for every choice of ghost costs. -/
theorem feasibleEvery (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (base : Finset (Edge R C))
    (hb : base ∈ F) (hn : enabled (∅ : Set C) base) (B : ℝ)
    (hp : amount w (fun _ => 0) base ≤ B) (S : Set C) (x : C → ℝ) :
    ∃ t ∈ F ∩ {t | enabled S t}, amount w x t ≤ B := by
  have he : enabled S base := fun c hc => False.elim (hn c hc)
  refine ⟨base,⟨hb,he⟩,?_⟩
  rw [samePrice (∅ : Set C) w x (fun _ => 0) (fun _ h => h.elim) base hn]
  exact hp

theorem readBound (F : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hfeas : ∀ x : C → ℝ, ∃ t ∈ F, amount w x t ≤ q*B) (z : ℂ) (d : ℕ) (x : C → ℝ) :
    ‖readValue F w z d (Real.exp ((max z.re 0*q)*B)) x‖ ≤ 1 := by
  classical
  by_cases hx : ∀ c, 0 ≤ x c
  · simp only [readValue,if_pos hx,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.exp_nonneg _))]
    rw [← div_eq_inv_mul]
    exact (div_le_one (Real.exp_pos _)).mpr (dominated F w x hw hx q B hq hB (hfeas x) z d)
  · simp [readValue,hx]

theorem exactRead (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (hw : ∀ r c, 0 ≤ w r c)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∀ x : C → ℝ, ∃ t ∈ F, amount w x t ≤ B)
    (z : ℂ) (d : ℕ) (D : ℝ) (S : Finset C) (x : C → ℝ) (hS : cheap B x = S) :
    readValue F w z d D x = readValue (F ∩ {t | enabled (S : Set C) t}) w z d D
      (fill S B (fun i => x i)) := by
  classical
  let y := fill S B (fun i => x i)
  have hy (c : C) (hc : c ∈ S) : x c = y c := by simp [y,fill,hc]
  have eqS : {c | x c ≤ B} = (S : Set C) := by
    ext c
    rw [← hS]
    exact (mem_cheap B x c).symm
  by_cases hx : ∀ c, 0 ≤ x c
  · have hy₀ : ∀ c, 0 ≤ y c := by
      intro c
      by_cases hc : c ∈ S
      · rw [← hy c hc]
        exact hx c
      · simp [y,fill,hc]; linarith
    change readValue F w z d D x = readValue _ w z d D y
    simp only [readValue,if_pos hx,if_pos hy₀]
    rw [readOnCheap F S w x y hw hx B eqS hy (hfeas x) z d]
  · have hy₀ : ¬∀ c, 0 ≤ y c := by
      push_neg at hx
      obtain ⟨c,hc⟩ := hx
      have hmem : c ∈ (S : Set C) := eqS ▸ (show c ∈ {j | x j ≤ B} from hc.le.trans hB)
      intro hy'
      exact (not_le_of_gt hc) ((hy c hmem).symm ▸ hy' c)
    change readValue F w z d D x = readValue _ w z d D y
    simp [readValue,hx,hy₀]

/-- The quantitative ghost expansion applied to the physical matching
statistic, after division by its fixed ordinary-board exponential bound. -/
theorem matchingExpansion (F : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (base : Finset (Edge R C)) (hbase : base ∈ F)
    (hn : enabled (∅ : Set C) base) (q B : ℝ) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hB : 0 ≤ B)
    (hp : amount w (fun _ => 0) base ≤ q*B) (h : ℝ) (hh : 0 < h) (z : ℂ) (d : ℕ) :
    let D := Real.exp ((max z.re 0*q)*B)
    let Y := readValue F w z d D
    let V := fun (S : Finset C) (v : S → ℝ) =>
      readValue (F ∩ {s | enabled (S : Set C) s}) w z d D (fill S B v)
    ‖(h^d)⁻¹ • (∫ x, Y x ∂law C h) -
       ∑ S ∈ (Finset.univ : Finset C).powersetCard d, ∫ v in cube (↥S) B, V S v‖ ≤
      h* B^(d+1) * ((Fintype.card C : ℝ) * ((Fintype.card C).choose d : ℝ) +
        ((Fintype.card C).choose (d+1) : ℝ)) := by
  classical
  let D := Real.exp ((max z.re 0*q)*B)
  have every (S : Set C) (x : C → ℝ) :=
    feasibleEvery F w base hbase hn (q*B) hp S x
  have feasible (x : C → ℝ) : ∃ t ∈ F, amount w x t ≤ q*B := by
    obtain ⟨t,ht,hp'⟩ := every univ x
    exact ⟨t,ht.1,hp'⟩
  have feasibleB (x : C → ℝ) : ∃ t ∈ F, amount w x t ≤ B := by
    obtain ⟨t,ht,hp'⟩ := feasible x
    exact ⟨t,ht,hp'.trans (by nlinarith)⟩
  apply WastlundGhostLimit.expansion hh hB d (readValue F w z d D)
    (measurableRead F w z d D) (readBound F w hw q B hq hB feasible z d)
  · intro S
    exact (measurableRead _ w z d D).comp (measurableFill S B)
  · intro S v _
    exact readBound _ w hw q B hq hB (every (S : Set C)) z d _
  · intro x hsmall
    by_cases hx : ∀ c, 0 ≤ x c
    · simp only [readValue,if_pos hx]
      rw [noCheap hw hx B (feasibleB x) z d hsmall,smul_zero]
    · simp [readValue,hx]
  · intro S _ x hS
    exact exactRead F w hw B hB feasibleB z d D S x hS

end WastlundGhostStatisticLimit

end

/- Source module: GhostColumnInsertCube -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnInsertCube
open WastlundGhostVolume WastlundGhostColumnMeasure WastlundGhostStatisticLimit

variable {C : Type*} [Fintype C] [DecidableEq C]

def idxFun (S : Finset C) (b : C) : S ⊕ Unit → ↥(insert b S)
  | .inl i => ⟨i.val,Finset.mem_insert_of_mem i.property⟩
  | .inr _ => ⟨b,Finset.mem_insert_self _ _⟩

def idx (S : Finset C) (b : C) (hb : b∉S) : S ⊕ Unit ≃ ↥(insert b S) :=
  Equiv.ofBijective (idxFun S b) (by
    constructor
    · rintro (i|i) (j|j) he
      · have h : i.val=j.val := congrArg (fun q : ↥(insert b S) => q.val) he
        exact congrArg Sum.inl (Subtype.ext h)
      · have h : i.val=b := congrArg (fun q : ↥(insert b S) => q.val) he
        exact (hb (h ▸ i.property)).elim
      · have h : b=j.val := congrArg (fun q : ↥(insert b S) => q.val) he
        exact (hb (h.symm ▸ j.property)).elim
      · cases i; cases j; rfl
    · rintro ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hs
      · exact ⟨.inr (),rfl⟩
      · exact ⟨.inl ⟨j,hs⟩,rfl⟩)

def join (S : Finset C) (b : C) (hb : b∉S) :
    ((S → ℝ) × ℝ) ≃ᵐ (↥(insert b S) → ℝ) :=
  (((MeasurableEquiv.refl (S → ℝ)).prodCongr (MeasurableEquiv.funUnique Unit ℝ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : S ⊕ Unit => ℝ)).symm).trans (coord (idx S b hb))

theorem atOld (S : Finset C) (b : C) (hb : b∉S) (v : S → ℝ) (t : ℝ) (i : S) :
    join S b hb (v,t) ⟨i.val,Finset.mem_insert_of_mem i.property⟩ = v i :=
  evalCoord (idx S b hb) _ (Sum.inl i)

theorem atNew (S : Finset C) (b : C) (hb : b∉S) (v : S → ℝ) (t : ℝ) :
    join S b hb (v,t) ⟨b,Finset.mem_insert_self _ _⟩ = t :=
  evalCoord (idx S b hb) _ (Sum.inr ())

theorem fillJoin (S : Finset C) (b : C) (hb : b∉S) (B : ℝ) (v : S → ℝ) (t : ℝ) :
    fill (insert b S) B (join S b hb (v,t)) = Function.update (fill S B v) b t := by
  funext j
  by_cases he : j=b
  · subst j
    simp only [fill,Finset.mem_insert_self,dif_pos,Function.update_self]
    exact atNew S b hb v t
  · rw [Function.update_of_ne he]
    by_cases hj : j∈S
    · simp only [fill,dif_pos hj,dif_pos (Finset.mem_insert_of_mem hj)]
      exact atOld S b hb v t ⟨j,hj⟩
    · have hn : j∉insert b S := by simpa only [Finset.mem_insert,not_or] using And.intro he hj
      simp [fill,hn,hj]

theorem preserves (S : Finset C) (b : C) (hb : b∉S) :
    MeasurePreserving (join S b hb) volume volume := by
  have h₁ := (MeasurePreserving.id (volume : Measure (S → ℝ))).prod
    (MeasurePreserving.symm (MeasurableEquiv.funUnique Unit ℝ) (volume_preserving_funUnique Unit ℝ))
  have h₂ := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : S ⊕ Unit => ℝ)
  have h₃ := volume_measurePreserving_piCongrLeft (fun _ : ↥(insert b S) => ℝ) (idx S b hb)
  exact h₃.comp (h₂.comp h₁)

theorem preimageCube (S : Finset C) (b : C) (hb : b∉S) (B : ℝ) :
    (join S b hb) ⁻¹' cube (↥(insert b S)) B = cube (↥S) B ×ˢ Icc 0 B := by
  ext p
  rcases p with ⟨v,t⟩
  change (_ ∧ _) ↔ (_ ∧ _)
  constructor
  · rintro ⟨hl,hu⟩
    have lo (i : S) : 0 ≤ v i := by
      rw [←atOld S b hb v t i]
      exact hl _
    have up (i : S) : v i ≤ B := by
      rw [←atOld S b hb v t i]
      exact hu _
    have lot : 0 ≤ t := by rw [←atNew S b hb v t]; exact hl _
    have upt : t ≤ B := by rw [←atNew S b hb v t]; exact hu _
    exact ⟨⟨lo,up⟩,lot,upt⟩
  · rintro ⟨⟨hl,hu⟩,⟨ht,hT⟩⟩
    constructor
    · rintro ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hs
      · simpa only [atNew] using ht
      · exact (atOld S b hb v t ⟨j,hs⟩).symm ▸ hl _
    · rintro ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hs
      · simpa only [atNew] using hT
      · exact (atOld S b hb v t ⟨j,hs⟩).symm ▸ hu _

theorem insertion (S : Finset C) (b : C) (hb : b∉S) (B : ℝ) (hB : 0 ≤ B)
    (Y : (↥(insert b S) → ℝ) → ℂ) (hi : IntegrableOn Y (cube (↥(insert b S)) B)) :
    (∫ y in cube (↥(insert b S)) B, Y y) =
    ∫ v in cube (↥S) B, ∫ t in (0:ℝ)..B, Y (join S b hb (v,t)) := by
  let e := join S b hb
  have h := (preserves S b hb).restrict_preimage (measurableSet_Icc :
      MeasurableSet (cube (↥(insert b S)) B))
  rw [preimageCube] at h
  change MeasurePreserving e (((volume : Measure (S → ℝ)).prod (volume : Measure ℝ)).restrict
    (cube (↥S) B ×ˢ Icc 0 B)) (volume.restrict (cube (↥(insert b S)) B)) at h
  rw [←Measure.prod_restrict] at h
  have hcomp := (h.integrable_comp_emb e.measurableEmbedding).mpr hi
  rw [← h.integral_comp' Y, integral_prod (fun p => Y (e p)) hcomp]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  change (∫ t in Icc (0:ℝ) B, Y (e (v,t))) = ∫ t in (0:ℝ)..B, Y (e (v,t))
  rw [intervalIntegral.integral_of_le hB,integral_Icc_eq_integral_Ioc]

end WastlundGhostColumnInsertCube

end

/- Source module: GhostBoardMoments -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostBoardMoments

open WastlundExponentialBoard

/-- Sum of the ordinary entries used as the ghost cutoff. -/
def boardTotal {m n : ℕ} (a : Fin m → Fin n → ℝ) : ℝ := ∑ i, ∑ j, a i j

/-- The density times the exponential moment integrand is `exp ((t - 1) * x)`. -/
theorem axis_exp_integrable {t : ℝ} (ht : t < 1) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (expMeasure 1) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) := by fun_prop
  rw [unitExponentialDensity, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have heq : (fun x : ℝ => (ENNReal.ofReal (Real.exp (-x))).toReal • Real.exp (t * x)) =
      fun x : ℝ => Real.exp ((t - 1) * x) := by
    funext x
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_mul_Ioi (sub_neg.mpr ht) 0)

/-- The two independent finite products preserve every exponent `t < 1`. -/
theorem board_exp_integrable (m n : ℕ) {t : ℝ} (ht : t < 1) :
    Integrable (fun a => Real.exp (t * boardTotal a)) (boardLaw m n) := by
  classical
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hr : Integrable (fun r : Fin n → ℝ => ∏ j, Real.exp (t * r j)) (rowLaw n) :=
    Integrable.fintype_prod (fun _ : Fin n => axis_exp_integrable ht)
  have hb : Integrable (fun a : Fin m → Fin n → ℝ => ∏ i, ∏ j, Real.exp (t * a i j))
      (boardLaw m n) := Integrable.fintype_prod (fun _ : Fin m => hr)
  simpa only [boardTotal, Finset.mul_sum, Real.exp_sum] using hb

/-- Every natural moment of the ordinary board sum is finite, including for an empty board. -/
theorem board_pow_integrable (m n p : ℕ) :
    Integrable (fun a => boardTotal a ^ p) (boardLaw m n) := by
  apply integrable_pow_of_mem_interior_integrableExpSet _ p
  have hs : Iio (1 : ℝ) ⊆ integrableExpSet boardTotal (boardLaw m n) := by
    intro t ht
    exact board_exp_integrable m n ht
  exact interior_maximal hs isOpen_Iio (Set.mem_Iio.mpr (show (0 : ℝ) < 1 by norm_num))

end WastlundGhostBoardMoments

end

/- Source module: GhostTiltMoment -/
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace WastlundGhostTiltMoment

open WastlundExponentialBoard WastlundGhostBoardMoments

/-- Every tilt below the unit exponential rate lies in the interior of the
domain of the board sum's moment generating function. -/
theorem board_mem_interior (m n : ℕ) {t : ℝ} (ht : t < 1) :
    t ∈ interior (integrableExpSet boardTotal (boardLaw m n)) := by
  have hs : Iio (1 : ℝ) ⊆ integrableExpSet boardTotal (boardLaw m n) := by
    intro u hu
    exact board_exp_integrable m n hu
  exact interior_maximal hs isOpen_Iio (Set.mem_Iio.mpr ht)

/-- Absolute polynomial moments stay integrable after tilting the board sum. -/
theorem tilted_abs_pow_integrable (m n p : ℕ) {t : ℝ} (ht : t < 1) :
    Integrable (fun a => |boardTotal a| ^ p * Real.exp (t * boardTotal a))
      (boardLaw m n) :=
  integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet (board_mem_interior m n ht) p

end WastlundGhostTiltMoment

end

/- Source module: GhostBoardSections -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostBoardSections

open WastlundExponentialBoard WastlundGhostBoardMoments WastlundGhostVolume

abbrev Board (m n : ℕ) := Fin m → Fin n → ℝ

theorem measurableTotal (m n : ℕ) : Measurable (@boardTotal m n) := by
  unfold boardTotal
  fun_prop

theorem ae_nonnegative (m n : ℕ) :
    ∀ᵐ a ∂boardLaw m n, ∀ i j, 0 ≤ a i j := by
  let S : Set (Board m n) := {a | ∀ i j, 0 ≤ a i j}
  have hs : MeasurableSet S := by
    dsimp [S]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le measurable_const ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [boardDensity]
  have hf : Measurable (fun a : Board m n =>
      ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, a i j)))) := by fun_prop
  rw [ae_withDensity_iff hf]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Board m n))) hs] with a ha
  exact fun _ => ha

theorem ae_total_nonnegative (m n : ℕ) :
    ∀ᵐ a ∂boardLaw m n, 0 ≤ boardTotal a :=
  (ae_nonnegative m n).mono fun a ha =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ha i j

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

theorem measurableCubeSet {B : Ω → ℝ} (hB : Measurable B) :
    MeasurableSet {p : Ω × (ι → ℝ) | p.2 ∈ cube ι (B p.1)} := by
  have hv (i : ι) : Measurable (fun p : Ω × (ι → ℝ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  change MeasurableSet {p : Ω × (ι → ℝ) | (∀ i, 0 ≤ p.2 i) ∧ ∀ i, p.2 i ≤ B p.1}
  simp only [Set.setOf_and, Set.setOf_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (hv i)).inter
    (MeasurableSet.iInter fun i => measurableSet_le (hv i) (hB.comp measurable_fst))

theorem measurableCubeIntegral {B : Ω → ℝ} (hB : Measurable B)
    (F : Ω × (ι → ℝ) → ℂ) (hF : Measurable F) :
    Measurable (fun a => ∫ v in cube ι (B a), F (a,v)) := by
  classical
  let E := {p : Ω × (ι → ℝ) | p.2 ∈ cube ι (B p.1)}
  have hi : Measurable (fun a : Ω => ∫ v : ι → ℝ, E.indicator F (a,v)) :=
    (hF.indicator (measurableCubeSet hB)).stronglyMeasurable.integral_prod_right'.measurable
  have he (a : Ω) : (fun v : ι → ℝ => E.indicator F (a,v)) =
      (cube ι (B a)).indicator (fun v => F (a,v)) := by
    funext v
    by_cases h : v ∈ cube ι (B a)
    · have hg : (a,v) ∈ E := h
      rw [Set.indicator_of_mem hg, Set.indicator_of_mem h]
    · have hg : (a,v) ∉ E := h
      rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem h]
  simpa only [he, integral_indicator measurableSet_Icc] using hi

theorem cubeNorm {B D : ℝ} (hB : 0 ≤ B) (F : (ι → ℝ) → ℂ)
    (hb : ∀ v ∈ cube ι B, ‖F v‖ ≤ D) :
    ‖∫ v in cube ι B, F v‖ ≤ D * B ^ Fintype.card ι := by
  have hv : (volume : Measure (ι → ℝ)).real (cube ι B) = B ^ Fintype.card ι := by
    change (volume (Icc (fun _ : ι => (0 : ℝ)) (fun _ => B))).toReal = _
    rw [Real.volume_Icc_pi_toReal (fun _ => hB)]
    simp
  rw [← hv]
  exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hb

end WastlundGhostBoardSections

end

/- Source module: GhostAverage -/
noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace WastlundGhostAverage

/-- Average the conditional small-rate estimate using only the ordinary
board cutoff's (d+1)-st moment. Both integrals refer to the same board. -/
theorem averageError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h c : ℝ)
    (d : ℕ) (B : Ω → ℝ) (A L : Ω → ℂ)
    (hA : Integrable A μ) (hL : Integrable L μ)
    (hB : Integrable (fun ω => B ω ^ (d+1)) μ)
    (err : ∀ᵐ ω ∂μ, ‖A ω - L ω‖ ≤ h * B ω ^ (d+1) * c) :
    ‖(∫ ω, A ω ∂μ) - (∫ ω, L ω ∂μ)‖ ≤
      h * (∫ ω, B ω ^ (d+1) ∂μ) * c := by
  have hi : Integrable (fun ω => (h*c) * B ω ^ (d+1)) μ := hB.const_mul _
  rw [← integral_sub hA hL]
  calc
    _ ≤ ∫ ω, (h*c) * B ω^(d+1) ∂μ := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [err] with ω hω
      calc
        _ ≤ h * B ω^(d+1) * c := hω
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

/-- A uniform linear error yields the one-sided ghost-rate limit. -/
theorem rightLimit (A : ℝ → ℂ) (L : ℂ) (c : ℝ)
    (err : ∀ h, 0 < h → ‖A h - L‖ ≤ h*c) :
    Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hp : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), ‖A h - L‖ ≤ h*c := hp.mono fun h hh => err h hh
  have ht : Tendsto (fun h : ℝ => h*c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => h*c) := by fun_prop
    have ht₀ : Tendsto (fun h : ℝ => h*c) (𝓝[>] (0:ℝ)) (𝓝 (0*c)) := hc.continuousWithinAt
    simpa using ht₀
  have hd : Tendsto (fun h : ℝ => A h - L) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero_norm' he ht
  simpa only [sub_add_cancel, zero_add] using hd.add
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => L) (𝓝[>] (0:ℝ)) (𝓝 L))

end WastlundGhostAverage

end

/- Source module: GhostBoardLimit -/
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardLimit

open WastlundGhostBoardSections WastlundGhostBoardMoments WastlundGhostTiltMoment
open WastlundExponentialBoard WastlundGhostVolume WastlundGhostDisintegration

variable {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Strata (m n : ℕ) (ι : Type*) := (S : Finset ι) → Board m n × (S → ℝ) → ℂ

def current (d : ℕ) (Y : Board m n × (ι → ℝ) → ℂ) (h : ℝ) (a : Board m n) : ℂ :=
  (h^d)⁻¹ • ∫ x, Y (a,x) ∂law ι h

def cubeSum (d : ℕ) (V : Strata m n ι) (a : Board m n) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, ∫ v in cube (↥S) (boardTotal a), V S (a,v)

def errorConstant (ι : Type*) [Fintype ι] (d : ℕ) : ℝ :=
  (Fintype.card ι : ℝ) * ((Fintype.card ι).choose d : ℝ) +
  ((Fintype.card ι).choose (d+1) : ℝ)

theorem measurableCurrent (d : ℕ) (Y : Board m n × (ι → ℝ) → ℂ) (hY : Measurable Y)
    {h : ℝ} (hh : 0 < h) : Measurable (current d Y h) := by
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  exact (continuous_const_smul ((h^d)⁻¹ : ℝ)).measurable.comp
    hY.stronglyMeasurable.integral_prod_right'.measurable

theorem measurableCubeSum (d : ℕ) (V : Strata m n ι) (hV : ∀ S, Measurable (V S)) :
    Measurable (cubeSum d V) :=
  Finset.measurable_sum _ fun S _ => measurableCubeIntegral (measurableTotal m n) (V S) (hV S)

theorem integrableCubeSum (d : ℕ) {t : ℝ} (ht : t < 1) (V : Strata m n ι)
    (hV : ∀ S, Measurable (V S))
    (hb : ∀ᵐ a ∂boardLaw m n, ∀ (S : Finset ι) (v : S → ℝ),
      v ∈ cube (↥S) (boardTotal a) → ‖V S (a,v)‖ ≤ Real.exp (t * boardTotal a)) :
    Integrable (cubeSum d V) (boardLaw m n) := by
  apply integrable_finsetSum
  intro S _
  apply (tilted_abs_pow_integrable m n (Fintype.card S) ht).mono'
    (measurableCubeIntegral (measurableTotal m n) (V S) (hV S)).aestronglyMeasurable
  filter_upwards [hb, ae_total_nonnegative m n] with a ha hn
  simpa only [abs_of_nonneg hn, mul_comm] using
    cubeNorm hn (fun v : S → ℝ => V S (a,v)) (ha S)

theorem normalize (d : ℕ) (Y : Board m n × (ι → ℝ) → ℂ) (V : Strata m n ι)
    (h D : ℝ) (a : Board m n) :
    (h^d)⁻¹ • (∫ x, D⁻¹ • Y (a,x) ∂law ι h) -
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard d,
        ∫ v in cube (↥S) (boardTotal a), D⁻¹ • V S (a,v)) =
      D⁻¹ • (current d Y h a - cubeSum d V a) := by
  simp only [current, cubeSum, integral_smul, smul_sub, Finset.smul_sum]
  rw [smul_comm ((h^d)⁻¹) (D⁻¹)]

/-- The fixed-board estimates from either matching statistic use the same tilt normalization. -/
def ConditionalEstimate (d : ℕ) (t h : ℝ)
    (Y : Board m n × (ι → ℝ) → ℂ) (V : Strata m n ι) : Prop :=
  ∀ᵐ a ∂boardLaw m n,
    let D := Real.exp (t * boardTotal a)
    ‖(h^d)⁻¹ • (∫ x, D⁻¹ • Y (a,x) ∂law ι h) -
      (∑ S ∈ (Finset.univ : Finset ι).powersetCard d,
        ∫ v in cube (↥S) (boardTotal a), D⁻¹ • V S (a,v))‖ ≤
        h * boardTotal a ^ (d+1) * errorConstant ι d

theorem pointError (d : ℕ) (t h : ℝ) (Y : Board m n × (ι → ℝ) → ℂ) (V : Strata m n ι)
    (hp : ConditionalEstimate d t h Y V) :
    ∀ᵐ a ∂boardLaw m n, ‖current d Y h a - cubeSum d V a‖ ≤
        (h * errorConstant ι d) * (|boardTotal a|^(d+1) * Real.exp (t * boardTotal a)) := by
  filter_upwards [hp, ae_total_nonnegative m n] with a ha hn
  dsimp only at ha
  rw [normalize, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.exp_nonneg _))] at ha
  have he := mul_le_mul_of_nonneg_left ha (Real.exp_nonneg (t * boardTotal a))
  rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul] at he
  calc
    _ ≤ _ := he
    _ = _ := by rw [abs_of_nonneg hn]; ring

/-- Averaging the quantitative expansion preserves its linear order in the rate. -/
theorem averageError (d : ℕ) {t h : ℝ} (ht : t < 1) (hh : 0 < h)
    (Y : Board m n × (ι → ℝ) → ℂ) (hY : Measurable Y) (V : Strata m n ι)
    (hV : ∀ S, Measurable (V S))
    (hb : ∀ᵐ a ∂boardLaw m n, ∀ (S : Finset ι) (v : S → ℝ),
      v ∈ cube (↥S) (boardTotal a) → ‖V S (a,v)‖ ≤ Real.exp (t * boardTotal a))
    (hp : ConditionalEstimate d t h Y V) :
    ‖(∫ a, current d Y h a ∂boardLaw m n) - (∫ a, cubeSum d V a ∂boardLaw m n)‖ ≤
      h * (errorConstant ι d *
        ∫ a, |boardTotal a| ^ (d+1) * Real.exp (t * boardTotal a) ∂boardLaw m n) := by
  have he := pointError d t h Y V hp
  have hi := (tilted_abs_pow_integrable m n (d+1) ht).const_mul (h * errorConstant ι d)
  have hD : Integrable (fun a => current d Y h a - cubeSum d V a) (boardLaw m n) :=
    hi.mono' ((measurableCurrent d Y hY hh).sub (measurableCubeSum d V hV)).aestronglyMeasurable he
  have hL := integrableCubeSum d ht V hV hb
  have hA : Integrable (current d Y h) (boardLaw m n) := by
    apply (hD.add hL).congr
    exact Filter.Eventually.of_forall fun a => sub_add_cancel (current d Y h a) (cubeSum d V a)
  rw [← integral_sub hA hL]
  calc
    _ ≤ ∫ a, (h * errorConstant ι d) *
        (|boardTotal a|^(d+1) * Real.exp (t * boardTotal a)) ∂boardLaw m n :=
      norm_integral_le_of_norm_le hi he
    _ = _ := by rw [integral_const_mul]; ring

theorem averagedLimit (d : ℕ) {t : ℝ} (ht : t < 1)
    (Y : Board m n × (ι → ℝ) → ℂ) (hY : Measurable Y) (V : Strata m n ι)
    (hV : ∀ S, Measurable (V S))
    (hb : ∀ᵐ a ∂boardLaw m n, ∀ (S : Finset ι) (v : S → ℝ),
      v ∈ cube (↥S) (boardTotal a) → ‖V S (a,v)‖ ≤ Real.exp (t * boardTotal a))
    (hp : ∀ h, 0 < h → ConditionalEstimate d t h Y V) :
    Tendsto (fun h => ∫ a, current d Y h a ∂boardLaw m n) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ a, cubeSum d V a ∂boardLaw m n)) :=
  WastlundGhostAverage.rightLimit _ _ _ fun h hh => averageError d ht hh Y hY V hV hb (hp h hh)

end WastlundGhostBoardLimit

end

/- Source module: GhostBoardObservable -/
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostBoardObservable

open WastlundGhostDeletion WastlundGhostStatistic WastlundGhostMixed WastlundGhostStatisticLimit
open WastlundGhostBoardSections WastlundGhostBoardMoments WastlundGhostVolume

variable {Ω R C : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype C]
  {w : Ω → R → C → ℝ} {x : Ω → C → ℝ}

theorem jointAmount (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (s : Finset (Edge R C)) :
    Measurable (fun p => amount (w p) (x p) s) := by
  classical
  apply Finset.measurable_sum
  rintro ⟨o,c⟩ _
  cases o with
  | none => exact hx c
  | some r => exact hw r c

theorem jointBest (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (F : Set (Finset (Edge R C))) (s : Finset (Edge R C)) :
    MeasurableSet {p | best F (w p) (x p) s} := by
  classical
  unfold best
  by_cases hs : s ∈ F
  · simp only [hs, true_and, Set.setOf_forall]
    exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
      measurableSet_le (jointAmount hw hx s) (jointAmount hw hx t)
  · simp [hs]

theorem jointUnique (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (F : Set (Finset (Edge R C))) (s : Finset (Edge R C)) :
    MeasurableSet {p | uniqueBest F (w p) (x p) s} := by
  classical
  have h (t : Finset (Edge R C)) : MeasurableSet {p | best F (w p) (x p) t → t=s} := by
    by_cases e : t=s
    · simp [e]
    · have he : {p | best F (w p) (x p) t → t=s} = {p | best F (w p) (x p) t}ᶜ := by
        ext p
        simp [e]
      rw [he]
      exact (jointBest hw hx F t).compl
  change MeasurableSet ({p | best F (w p) (x p) s} ∩ {p | ∀ t, best F (w p) (x p) t → t=s})
  exact (jointBest hw hx F s).inter (by simp_rw [Set.setOf_forall]; exact MeasurableSet.iInter h)

theorem jointRecorded (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (F : Set (Finset (Edge R C))) (z : ℂ) (d : ℕ) :
    Measurable (fun p => recorded F (w p) (x p) z d) := by
  classical
  unfold recorded
  apply Finset.measurable_sum
  intro s _
  by_cases hd : (ghostColumns s).card=d
  · simp only [hd,and_true]
    apply Measurable.ite (jointUnique hw hx F s) _ measurable_const
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (jointAmount hw hx s)))
  · simp [hd,measurable_const]

theorem jointMixed (hw : ∀ r c, Measurable (fun p => w p r c))
    (hx : ∀ c, Measurable (fun p => x p c)) (small large : Set (Finset (Edge R C)))
    (z : ℂ) (d : ℕ) : Measurable (fun p => mixed small large (w p) (x p) z d) := by
  classical
  apply (jointRecorded hw hx small 0 d).mul
  exact Finset.measurable_sum _ fun j _ => jointRecorded hw hx large z j

theorem measurableBoardEntry {m n : ℕ} {T : Type*} [MeasurableSpace T]
    (r : Fin m) (c : Fin n) : Measurable (fun p : Board m n × T => p.1 r c) :=
  (measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_fst)

theorem jointFill [DecidableEq C] {B : Ω → ℝ} (hB : Measurable B) (S : Finset C) (c : C) :
    Measurable (fun p : Ω × (S → ℝ) => fill S (B p.1) p.2 c) := by
  classical
  by_cases hc : c ∈ S
  · simp only [fill, dif_pos hc]
    fun_prop
  · simp only [fill, dif_neg hc]
    fun_prop

theorem fill_nonnegative [DecidableEq C] {B : ℝ} (hB : 0 ≤ B) (S : Finset C)
    {v : S → ℝ} (hv : v ∈ cube (↥S) B) (c : C) : 0 ≤ fill S B v c := by
  classical
  by_cases hc : c ∈ S
  · simpa only [fill, dif_pos hc] using hv.1 (⟨c,hc⟩ : S)
  · simp only [fill, dif_neg hc]
    linarith

end WastlundGhostBoardObservable

end

/- Source module: GhostMixedLimit -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostMixedLimit

open WastlundGhostStatistic WastlundGhostDeletion WastlundGhostMixed WastlundGhostStatisticLimit
open WastlundGhostClassifier WastlundGhostVolume WastlundGhostDisintegration

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]

theorem mixedBound (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hs : ∃ t ∈ small, amount w x t ≤ q*B) (hl : ∃ t ∈ large, amount w x t ≤ q*B) (z : ℂ) (d : ℕ) :
    ‖mixed small large w x z d‖ ≤ Real.exp ((max z.re 0*q)*B) := by
  classical
  have hmark : ‖recorded small w x 0 d‖ ≤ 1 := by
    simpa using (dominated small w x hw hx q B hq hB hs 0 d)
  have hfull : ‖fullValue large w x z‖ ≤ Real.exp ((max z.re 0*q)*B) := by
    by_cases hh : ∃ s, uniqueBest large w x s
    · obtain ⟨s,hs'⟩ := hh
      rw [fullWinner large w x z s hs',← onWinner z hs' (d := (ghostColumns s).card) rfl]
      exact dominated large w x hw hx q B hq hB hl z _
    · rw [noFullWinner large w x z hh,norm_zero]
      exact Real.exp_nonneg _
  unfold mixed
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hmark (norm_nonneg _)).trans (by simpa using hfull)

def readMixed (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (z : ℂ)
    (d : ℕ) (D : ℝ) (x : C → ℝ) : ℂ := by
  classical
  exact if ∀ c, 0 ≤ x c then D⁻¹ • mixed small large w x z d else 0

theorem measurableMixedRead (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (z : ℂ)
    (d : ℕ) (D : ℝ) : Measurable (readMixed small large w z d D) := by
  classical
  have hn : MeasurableSet {x : C → ℝ | ∀ c, 0 ≤ x c} := by
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun c => measurableSet_le measurable_const (measurable_pi_apply c)
  have hr : Measurable (fun x => D⁻¹ • mixed small large w x z d) :=
    (continuous_const_smul D⁻¹).measurable.comp (measurableMixed small large w z d)
  exact Measurable.ite hn hr measurable_const

theorem boundRead (small large : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (q B : ℝ) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hs : ∀ x : C → ℝ, ∃ t ∈ small, amount w x t ≤ q*B)
    (hl : ∀ x : C → ℝ, ∃ t ∈ large, amount w x t ≤ q*B) (z : ℂ) (d : ℕ) (x : C → ℝ) :
    ‖readMixed small large w z d (Real.exp ((max z.re 0*q)*B)) x‖ ≤ 1 := by
  classical
  by_cases hx : ∀ c, 0 ≤ x c
  · simp only [readMixed,if_pos hx,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.exp_nonneg _))]
    rw [← div_eq_inv_mul]
    exact (div_le_one (Real.exp_pos _)).mpr (mixedBound small large w x hw hx q B hq hB (hs x) (hl x) z d)
  · simp [readMixed,hx]

theorem exactMixed (small large : Set (Finset (Edge R C))) (w : R → C → ℝ) (hw : ∀ r c, 0 ≤ w r c)
    (B : ℝ) (hB : 0 ≤ B) (hs : ∀ x : C → ℝ, ∃ t ∈ small, amount w x t ≤ B)
    (hl : ∀ x : C → ℝ, ∃ t ∈ large, amount w x t ≤ B)
    (z : ℂ) (d : ℕ) (D : ℝ) (S : Finset C) (x : C → ℝ) (hS : cheap B x=S) :
    readMixed small large w z d D x =
      readMixed (small ∩ {t | enabled (S:Set C) t}) (large ∩ {t | enabled (S:Set C) t})
        w z d D (fill S B (fun i => x i)) := by
  classical
  let y := fill S B (fun i => x i)
  have hy (c : C) (hc : c ∈ S) : x c = y c := by simp [y,fill,hc]
  have eqS : {c | x c ≤ B} = (S : Set C) := by
    ext c
    rw [← hS]
    exact (mem_cheap B x c).symm
  have hypos : (∀ c, 0 ≤ y c) ↔ (∀ c, 0 ≤ x c) := by
    constructor
    · intro h c
      by_cases hc : c ∈ S
      · rw [hy c hc]; exact h c
      · have hlarge : B < x c := by
          apply lt_of_not_ge
          intro h
          apply hc
          rw [← hS]
          exact (mem_cheap B x c).mpr h
        exact hB.trans hlarge.le
    · intro h c
      by_cases hc : c ∈ S
      · rw [← hy c hc]; exact h c
      · simp [y,fill,hc]; linarith
  change readMixed small large w z d D x = readMixed _ _ w z d D y
  by_cases hx : ∀ c, 0 ≤ x c
  · simp only [readMixed,if_pos hx,if_pos (hypos.mpr hx)]
    rw [mixedRead small large S w x y hw hx B eqS hy (hs x) (hl x) z d]
  · have hyneg : ¬∀ c, 0 ≤ y c := fun h => hx (hypos.mp h)
    simp only [readMixed,if_neg hx,if_neg hyneg]

/-- The coefficient expansion for the full price marked by the smaller
optimum's ghost count, under the actual iid ghost-column law. -/
theorem mixedExpansion (small large : Set (Finset (Edge R C))) (w : R → C → ℝ)
    (hw : ∀ r c, 0 ≤ w r c) (s t : Finset (Edge R C)) (hs : s∈small) (ht : t∈large)
    (hns : enabled (∅ : Set C) s) (hnt : enabled (∅ : Set C) t)
    (q B : ℝ) (hq : 0≤q) (hq₁ : q≤1) (hB : 0≤B)
    (hps : amount w (fun _ => 0) s ≤ q*B) (hpt : amount w (fun _ => 0) t ≤ q*B)
    (h : ℝ) (hh : 0<h) (z : ℂ) (d : ℕ) :
    let D := Real.exp ((max z.re 0*q)*B)
    let Y := readMixed small large w z d D
    let V := fun (S : Finset C) (v : S → ℝ) =>
      readMixed (small ∩ {a | enabled (S:Set C) a}) (large ∩ {a | enabled (S:Set C) a})
        w z d D (fill S B v)
    ‖(h^d)⁻¹ • (∫ x, Y x ∂law C h) -
       ∑ S ∈ (Finset.univ : Finset C).powersetCard d, ∫ v in cube (↥S) B, V S v‖ ≤
       h*B^(d+1)*((Fintype.card C:ℝ)*((Fintype.card C).choose d:ℝ)+((Fintype.card C).choose (d+1):ℝ)) := by
  classical
  let D := Real.exp ((max z.re 0*q)*B)
  have fs (S : Set C) (x : C → ℝ) := feasibleEvery small w s hs hns (q*B) hps S x
  have fl (S : Set C) (x : C → ℝ) := feasibleEvery large w t ht hnt (q*B) hpt S x
  have smallFit (x : C → ℝ) : ∃ a∈small, amount w x a ≤ q*B := by
    obtain ⟨a,ha,he⟩ := fs univ x
    exact ⟨a,ha.1,he⟩
  have largeFit (x : C → ℝ) : ∃ a∈large, amount w x a ≤ q*B := by
    obtain ⟨a,ha,he⟩ := fl univ x
    exact ⟨a,ha.1,he⟩
  have sub : q*B ≤ B := by nlinarith
  have sb (x : C → ℝ) : ∃ a∈small, amount w x a ≤ B := by
    obtain ⟨a,ha,he⟩ := smallFit x
    exact ⟨a,ha,he.trans sub⟩
  have lb (x : C → ℝ) : ∃ a∈large, amount w x a ≤ B := by
    obtain ⟨a,ha,he⟩ := largeFit x
    exact ⟨a,ha,he.trans sub⟩
  apply WastlundGhostLimit.expansion hh hB d (readMixed small large w z d D)
      (measurableMixedRead small large w z d D) (boundRead small large w hw q B hq hB smallFit largeFit z d)
  · intro S
    exact (measurableMixedRead _ _ w z d D).comp (measurableFill S B)
  · intro S v _
    exact boundRead _ _ w hw q B hq hB (fs (S:Set C)) (fl (S:Set C)) z d _
  · intro x hc
    by_cases hx : ∀ c, 0 ≤ x c
    · simp only [readMixed,if_pos hx]
      rw [mixedNoCheap small large w x hw hx B (sb x) z d hc,smul_zero]
    · simp [readMixed,hx]
  · intro S _ x he
    exact exactMixed small large w hw B hB sb lb z d D S x he

end WastlundGhostMixedLimit

end

/- Source module: GhostBoardMatchingLimit -/
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardMatchingLimit

open WastlundGhostBoardSections WastlundGhostBoardLimit WastlundGhostBoardObservable
open WastlundGhostBoardMoments WastlundExponentialBoard WastlundGhostVolume
open WastlundGhostDisintegration WastlundGhostStatistic WastlundGhostDeletion
open WastlundGhostStatisticLimit WastlundGhostMixed WastlundGhostMixedLimit

private def guard {ι : Type*} (D : ℝ) (x : ι → ℝ) (y : ℂ) : ℂ := by
  classical
  exact if ∀ c, 0 ≤ x c then D⁻¹ • y else 0

private theorem guardRecorded {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (D : ℝ) (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) (d : ℕ) :
    guard D x (recorded F w x z d) = readValue F w z d D x := by
  classical
  by_cases hx : ∀ c, 0 ≤ x c <;> simp only [guard,readValue,hx,if_true,if_false]

private theorem guardMixed {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (D : ℝ) (F G : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ) (z : ℂ) (d : ℕ) :
    guard D x (mixed F G w x z d) = readMixed F G w z d D x := by
  classical
  by_cases hx : ∀ c, 0 ≤ x c <;> simp only [guard,readMixed,hx,if_true,if_false]

private theorem removeGuards {ι : Type*} [Fintype ι] [DecidableEq ι] {B h : ℝ}
    (hB : 0 ≤ B) (hh : 0 < h) (D : ℝ) (d : ℕ) (Y : (ι → ℝ) → ℂ)
    (V : (S : Finset ι) → (S → ℝ) → ℂ) (K : ℝ)
    (hp : ‖(h^d)⁻¹ • (∫ x, guard D x (Y x) ∂law ι h) -
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, ∫ v in cube (↥S) B,
        guard D (fill S B v) (V S v)‖ ≤ K) :
    ‖(h^d)⁻¹ • (∫ x, D⁻¹ • Y x ∂law ι h) -
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard d, ∫ v in cube (↥S) B, D⁻¹ • V S v‖ ≤ K := by
  have hi : (∫ x, D⁻¹ • Y x ∂law ι h) = ∫ x, guard D x (Y x) ∂law ι h := by
    apply integral_congr_ae
    filter_upwards [WastlundGhostClassifier.ae_nonneg (ι := ι) hh] with x hx
    simp [guard,hx]
  have hv (S : Finset ι) : (∫ v in cube (↥S) B, D⁻¹ • V S v) =
      ∫ v in cube (↥S) B, guard D (fill S B v) (V S v) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hx
    simp [guard,fill_nonnegative hB S hx]
  simp only [hi,hv]
  exact hp

variable {m n : ℕ}
abbrev Family (m n : ℕ) := Set (Finset (Edge (Fin m) (Fin n)))

abbrev ordinaryCompetitor (F : Family m n) (q : ℝ) : Prop :=
  ∀ᵐ a ∂boardLaw m n, ∃ s ∈ F, enabled (∅ : Set (Fin n)) s ∧
    amount a (fun _ => 0) s ≤ q * boardTotal a

abbrev recordedData (F : Family m n) (z : ℂ) (d : ℕ) :
    Board m n × (Fin n → ℝ) → ℂ := fun p => recorded F p.1 p.2 z d

abbrev recordedCubes (F : Family m n) (z : ℂ) (d : ℕ) : Strata m n (Fin n) :=
  fun S p => recorded (F ∩ {s | enabled (S : Set (Fin n)) s})
    p.1 (fill S (boardTotal p.1) p.2) z d

abbrev mixedData (small large : Family m n) (z : ℂ) (d : ℕ) :
    Board m n × (Fin n → ℝ) → ℂ := fun p => mixed small large p.1 p.2 z d

abbrev mixedCubes (small large : Family m n) (z : ℂ) (d : ℕ) : Strata m n (Fin n) :=
  fun S p => mixed (small ∩ {s | enabled (S : Set (Fin n)) s})
    (large ∩ {s | enabled (S : Set (Fin n)) s}) p.1 (fill S (boardTotal p.1) p.2) z d

theorem recordedBoardLimit (F : Family m n) (z : ℂ) (d : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (ht : max z.re 0 * q < 1) (hcomp : ordinaryCompetitor F q) :
    Tendsto (fun h => ∫ a, current d (recordedData F z d) h a ∂boardLaw m n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m n)) := by
  classical
  refine averagedLimit d ht (recordedData F z d) ?_ (recordedCubes F z d) ?_ ?_ ?_
  · exact jointRecorded (fun r c => measurableBoardEntry r c)
      (fun c => (measurable_pi_apply c).comp measurable_snd) F z d
  · intro S
    exact jointRecorded (fun r c => measurableBoardEntry r c)
      (jointFill (measurableTotal m n) S) _ z d
  · filter_upwards [ae_nonnegative m n, ae_total_nonnegative m n, hcomp] with a ha hB hs
    obtain ⟨s,hs,hn,hp⟩ := hs
    intro S v hv
    apply dominated _ a _ ha (fill_nonnegative hB S hv) q _ hq hB _ z d
    exact feasibleEvery F a s hs hn (q*boardTotal a) hp (S : Set (Fin n)) _
  · intro h hh
    filter_upwards [ae_nonnegative m n, ae_total_nonnegative m n, hcomp] with a ha hB hs
    obtain ⟨s,hs,hn,hp⟩ := hs
    apply removeGuards hB hh
    simpa only [recordedData,recordedCubes,guardRecorded,errorConstant] using
      (matchingExpansion F a ha s hs hn q (boardTotal a) hq hq₁ hB hp h hh z d)

theorem mixedBoardLimit (small large : Family m n) (z : ℂ) (d : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (ht : max z.re 0 * q < 1)
    (hsmall : ordinaryCompetitor small q) (hlarge : ordinaryCompetitor large q) :
    Tendsto (fun h => ∫ a, current d (mixedData small large z d) h a ∂boardLaw m n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes small large z d) a ∂boardLaw m n)) := by
  classical
  refine averagedLimit d ht (mixedData small large z d) ?_ (mixedCubes small large z d) ?_ ?_ ?_
  · exact jointMixed (fun r c => measurableBoardEntry r c)
      (fun c => (measurable_pi_apply c).comp measurable_snd) small large z d
  · intro S
    exact jointMixed (fun r c => measurableBoardEntry r c)
      (jointFill (measurableTotal m n) S) _ _ z d
  · filter_upwards [ae_nonnegative m n,ae_total_nonnegative m n,hsmall,hlarge] with a ha hB hs ht'
    obtain ⟨s,hs,hsn,hps⟩ := hs
    obtain ⟨t,ht',htn,hpt⟩ := ht'
    intro S v hv
    exact mixedBound _ _ a _ ha (fill_nonnegative hB S hv) q _ hq hB
      (feasibleEvery small a s hs hsn _ hps (S : Set (Fin n)) _)
      (feasibleEvery large a t ht' htn _ hpt (S : Set (Fin n)) _) z d
  · intro h hh
    filter_upwards [ae_nonnegative m n,ae_total_nonnegative m n,hsmall,hlarge] with a ha hB hs ht'
    obtain ⟨s,hs,hsn,hps⟩ := hs
    obtain ⟨t,ht',htn,hpt⟩ := ht'
    apply removeGuards hB hh
    simpa only [mixedData,mixedCubes,guardMixed,errorConstant] using
      (mixedExpansion small large a ha s t hs ht' hsn htn q (boardTotal a) hq hq₁ hB
        hps hpt h hh z d)

end WastlundGhostBoardMatchingLimit

end

/- Source module: GhostColumnAveraging -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnAveraging
open WastlundGhostBoardLimit WastlundGhostBoardSections WastlundGhostBoardMatchingLimit
open WastlundGhostBoardMoments WastlundGhostBoardObservable WastlundGhostTiltMoment
open WastlundGhostStatistic WastlundGhostStatisticLimit WastlundGhostMixedLimit
open WastlundGhostVolume WastlundExponentialBoard

variable {m n : ℕ}
abbrev Vals (m n : ℕ) := Strata m n (Fin n)
def term (V : Vals m n) (S : Finset (Fin n)) (a : Board m n) :=
  ∫ v in cube (↥S) (boardTotal a), V S (a,v)
def avg (V : Vals m n) (S : Finset (Fin n)) :=
  ∫ a, term V S a ∂boardLaw m n

structure Bounds (V : Vals m n) (t : ℝ) : Prop where
  meas : ∀ S, Measurable (V S)
  bound : ∀ᵐ a ∂boardLaw m n, ∀ (S : Finset (Fin n)) (v : S → ℝ),
    v ∈ cube (↥S) (boardTotal a) → ‖V S (a,v)‖ ≤ Real.exp (t*boardTotal a)

theorem recordedBounds (F : Family m n) (z : ℂ) (d : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hc : ordinaryCompetitor F q) : Bounds (recordedCubes F z d) (max z.re 0*q) := by
  constructor
  · intro S
    exact jointRecorded (fun r c => measurableBoardEntry r c) (jointFill (measurableTotal m n) S) _ z d
  · filter_upwards [hc,ae_nonnegative m n,ae_total_nonnegative m n] with a h ha hB
    obtain ⟨s,hs,hn,hp⟩ := h
    intro S v hv
    exact dominated _ a _ ha (fill_nonnegative hB S hv) q _ hq hB
      (feasibleEvery F a s hs hn _ hp (S : Set (Fin n)) _) z d

theorem mixedBounds (F G : Family m n) (z : ℂ) (d : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hc : ordinaryCompetitor F q) (hc' : ordinaryCompetitor G q) :
    Bounds (mixedCubes F G z d) (max z.re 0*q) := by
  constructor
  · intro S
    exact jointMixed (fun r c => measurableBoardEntry r c) (jointFill (measurableTotal m n) S) _ _ z d
  · filter_upwards [hc,hc',ae_nonnegative m n,ae_total_nonnegative m n] with a h h' ha hB
    obtain ⟨s,hs,hn,hp⟩ := h
    obtain ⟨l,hl,hn',hp'⟩ := h'
    intro S v hv
    exact mixedBound _ _ a _ ha (fill_nonnegative hB S hv) q _ hq hB
      (feasibleEvery F a s hs hn _ hp (S : Set (Fin n)) _)
      (feasibleEvery G a l hl hn' _ hp' (S : Set (Fin n)) _) z d

theorem innerIntegrable {V : Vals m n} {t : ℝ} (h : Bounds V t) :
    ∀ᵐ a ∂boardLaw m n, ∀ S, IntegrableOn (fun v => V S (a,v)) (cube (↥S) (boardTotal a)) := by
  filter_upwards [h.bound] with a ha
  intro S
  let μ := (volume : Measure (S → ℝ)).restrict (cube (↥S) (boardTotal a))
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (cube (↥S) (boardTotal a))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hmeas := (h.meas S).comp (measurable_const.prodMk measurable_id :
    Measurable (fun v : S → ℝ => (a,v)))
  exact (integrable_const (μ:=μ) (Real.exp (t*boardTotal a))).mono' hmeas.aestronglyMeasurable
    ((ae_restrict_mem (μ:=volume) measurableSet_Icc).mono (fun v hv => ha S v hv))

theorem outerIntegrable {V : Vals m n} {t : ℝ} (h : Bounds V t) (ht : t<1) (S : Finset (Fin n)) :
    Integrable (term V S) (boardLaw m n) := by
  apply (tilted_abs_pow_integrable m n (Fintype.card S) ht).mono'
    (measurableCubeIntegral (measurableTotal m n) (V S) (h.meas S)).aestronglyMeasurable
  filter_upwards [h.bound,ae_total_nonnegative m n] with a ha hB
  simpa only [term,abs_of_nonneg hB,mul_comm] using cubeNorm hB (fun v : S → ℝ => V S (a,v)) (ha S)

theorem sumAverage {V : Vals m n} {t : ℝ} (h : Bounds V t) (ht : t<1) (d : ℕ) :
    (∫ a, cubeSum d V a ∂boardLaw m n) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, avg V S := by
  unfold cubeSum avg
  exact integral_finsetSum _ (fun S _ => outerIntegrable h ht S)

end WastlundGhostColumnAveraging

end

/- Source module: GhostCompetitor -/
noncomputable section

open Set
open scoped BigOperators

namespace WastlundGhostCompetitor
open WastlundGhostDeletion WastlundGhostPhysical WastlundGhostSwitch

/- The cyclic counting identity below is the private sum_translates proof
of W08, CostBounds.lean, commit 79d546b, with the Costs abbreviation expanded and Equiv.sum_comp disambiguated.
Here it selects an actual physical-support competitor in both matching families. -/
private theorem sum_translates {k m n : ℕ} [NeZero m] [NeZero n]
    (row : Fin k → Fin m) (col : Fin k → Fin n) (a : Fin m → Fin n → ℝ) :
    (∑ r : Fin m, ∑ s : Fin n, ∑ i : Fin k, a (row i + r) (col i + s)) =
      (k : ℝ) * ∑ r, ∑ s, a r s := by
  classical
  calc
    _ = ∑ r, ∑ i, ∑ s, a (row i + r) (col i + s) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ r, ∑ s, a (row i + r) (col i + s) := Finset.sum_comm
    _ = ∑ _i : Fin k, ∑ r, ∑ s, a r s := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ r, ∑ s, a (row i + r) s := by
          apply Finset.sum_congr rfl
          intro r _
          exact Equiv.sum_comp (Equiv.addLeft (col i)) (a (row i + r))
        _ = ∑ r, ∑ s, a r s :=
          Equiv.sum_comp (Equiv.addLeft (row i)) (fun r => ∑ s, a r s)
    _ = _ := by simp [nsmul_eq_mul]

theorem ordinaryTemplate {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (w : Fin m → Fin n → ℝ) :
    ∃ (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n),
      (∑ i, w (r i) (c i)) ≤ ((k:ℝ)/((m:ℝ)*n))*(∑ x, ∑ y, w x y) := by
  classical
  let row := Fin.castLEEmb hkm
  let col := Fin.castLEEmb hkn
  by_cases hk : k=0
  · subst k
    exact ⟨row,col,by simp⟩
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  let T := (Fin k ↪ Fin m) × (Fin k ↪ Fin n)
  let top : T := (row,col)
  let score (p : T) := ∑ i, w (p.1 i) (p.2 i)
  have he : (Finset.univ : Finset T).Nonempty := ⟨top,Finset.mem_univ _⟩
  obtain ⟨p,_,hmin⟩ := Finset.univ.exists_min_image score he
  refine ⟨p.1,p.2,?_⟩
  have hsh (x : Fin m) (y : Fin n) :
      score p ≤ ∑ i, w (row i + x) (col i + y) :=
    hmin (row.trans (Equiv.addRight x).toEmbedding,col.trans (Equiv.addRight y).toEmbedding) (Finset.mem_univ _)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    (fun x _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun y _ => hsh x y))
  rw [sum_translates] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  dsimp [score] at hsum
  linarith only [hsum]

def allOrdinary {k m n : ℕ} (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n) :
    Finset (Option (Fin m) × Fin n) :=
  edges (r.trans ⟨Sum.inl,Sum.inl_injective⟩) c

theorem supportTemplate {k m n : ℕ} (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n)
    (w : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    allOrdinary r c ∈ family k (∅ : Set (Fin n)) ∧
    amount w x (allOrdinary r c) = ∑ i, w (r i) (c i) := by
  classical
  let lift : Fin k ↪ Fin m ⊕ Fin n := r.trans ⟨Sum.inl,Sum.inl_injective⟩
  have hr : respects lift c := by intro i y e; cases e
  have hg : enabled (∅ : Set (Fin n)) (edges lift c) := by
    intro b hb
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hb
    have ho := congrArg Prod.fst hi
    change some (r i) = none at ho
    cases ho
  exact ⟨⟨edges_legal lift c hr,by simp [allOrdinary,edgesCard],hg⟩,price lift c w x⟩

theorem fullBase {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) (w : Fin m → Fin n → ℝ) :
    ∃ s ∈ family (R:=Fin m) k (∅ : Set (Fin n)), ∀ x,
      amount w x s ≤ ((k:ℝ)/((m:ℝ)*n))*(∑ i, ∑ j, w i j) := by
  obtain ⟨r,c,h⟩ := ordinaryTemplate hkm hkn w
  refine ⟨allOrdinary r c,(supportTemplate r c w (fun _ => 0)).1,fun x => ?_⟩
  rw [(supportTemplate r c w x).2]
  exact h

theorem deletedBase {k m n : ℕ} (hkm : k+1 ≤ m) (hkn : k ≤ n) (b : Fin (n+1))
    (w : Fin m → Fin (n+1) → ℝ) (hw : ∀ r c, 0 ≤ w r c) :
    ∃ s ∈ small (R:=Fin m) k (∅ : Set (Fin (n+1))) b, ∀ x,
      amount w x s ≤ (((k:ℝ)+1)/((m:ℝ)*(n+1)))*(∑ i, ∑ j, w i j) := by
  classical
  let reduced (r : Fin m) (j : Fin n) := w r (b.succAbove j)
  obtain ⟨r,c,h⟩ := ordinaryTemplate (show k ≤ m by omega) hkn reduced
  let c' := c.trans b.succAboveEmb
  have hav (e) (he : e ∈ allOrdinary r c') : e.2 ≠ b := by
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp he
    exact (congrArg Prod.snd hi) ▸ b.succAbove_ne (c i)
  refine ⟨allOrdinary r c',⟨(supportTemplate r c' w (fun _ => 0)).1,hav⟩,fun x => ?_⟩
  rw [(supportTemplate r c' w x).2]
  have htot : (∑ i, ∑ j, reduced i j) ≤ ∑ i, ∑ j, w i j := by
    apply Finset.sum_le_sum
    intro i _
    rw [Fin.sum_univ_succAbove (w i) b]
    exact le_add_of_nonneg_left (hw i b)
  have hpos : 0 ≤ ∑ i, ∑ j, reduced i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw i _
  have hf : (k:ℝ)/((m:ℝ)*n) ≤ ((k:ℝ)+1)/((m:ℝ)*(n+1)) := by
    by_cases hn : n=0
    · have hk : k=0 := by omega
      simp [hn,hk]
    · have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmineq := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ n by exact_mod_cast hkn) hm.le
      nlinarith
  exact h.trans ((mul_le_mul_of_nonneg_right hf hpos).trans
    (mul_le_mul_of_nonneg_left htot (by positivity)))

end WastlundGhostCompetitor

end

/- Source module: GhostBoardStages -/
noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardStages

open WastlundGhostBoardSections WastlundExponentialBoard WastlundGhostBoardMoments
open WastlundGhostBoardLimit WastlundGhostBoardMatchingLimit WastlundGhostCompetitor
open WastlundGhostDeletion WastlundGhostSwitch

def ratio (k m n : ℕ) : ℝ := (k : ℝ) / ((m:ℝ)*n)

theorem ratio_nonnegative (k m n : ℕ) : 0 ≤ ratio k m n := by
  unfold ratio
  positivity

theorem ratio_le_one {k m n : ℕ} (hkm : k ≤ m) : ratio k m n ≤ 1 := by
  by_cases hm : m=0
  · simp [ratio,hm]
  by_cases hn : n=0
  · simp [ratio,hn]
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hk' : (k:ℝ) ≤ m := by exact_mod_cast hkm
  apply (div_le_one (mul_pos hm' (lt_of_lt_of_le zero_lt_one hn'))).mpr
  exact hk'.trans (by nlinarith only [mul_nonneg hm'.le (sub_nonneg.mpr hn')])

theorem stageRatio {i k m n : ℕ} (hik : i ≤ k) (hkn : k ≤ n) :
    ratio i m (n-k+i) ≤ ratio k m n := by
  by_cases hm : m=0
  · simp [ratio,hm]
  by_cases hi : i=0
  · simpa [hi,ratio] using ratio_nonnegative k m n
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < ((n-k+i : ℕ):ℝ) := by exact_mod_cast (show 0 < n-k+i by omega)
  have hik' : (i:ℝ) ≤ k := by exact_mod_cast hik
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  unfold ratio
  rw [div_le_div_iff₀ (mul_pos hm' ha) (mul_pos hm' hn'),Nat.cast_add,Nat.cast_sub hkn]
  nlinarith only [mul_nonneg (mul_nonneg hm'.le (sub_nonneg.mpr hik')) (sub_nonneg.mpr hkn')]

theorem diskTilt {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) (z : ℂ)
    (hz : ‖z‖ < (m:ℝ)*n/k) : max z.re 0 * ratio k m n < 1 := by
  by_cases hk : k=0
  · simp [hk,ratio]
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmz : max z.re 0 ≤ ‖z‖ := max_le (Complex.re_le_norm z) (norm_nonneg _)
  unfold ratio
  rw [← mul_div_assoc,div_lt_one (mul_pos hm' hn')]
  exact (mul_le_mul_of_nonneg_right hmz hk'.le).trans_lt ((lt_div_iff₀ hk').mp hz)

theorem stageTilt {i k m n : ℕ} (hik : i ≤ k) (hkm : k ≤ m) (hkn : k ≤ n) (z : ℂ)
    (hz : ‖z‖ < (m:ℝ)*n/k) : max z.re 0 * ratio i m (n-k+i) < 1 :=
  (mul_le_mul_of_nonneg_left (stageRatio hik hkn) (le_max_right _ _)).trans_lt
    (diskTilt hkm hkn z hz)

theorem fullCompetitor {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) (S : Set (Fin n)) :
    ordinaryCompetitor (family (R:=Fin m) k S) (ratio k m n) := by
  apply Filter.Eventually.of_forall
  intro a
  obtain ⟨s,hs,hp⟩ := fullBase hkm hkn a
  refine ⟨s,⟨hs.1,hs.2.1,fun c hc => False.elim (hs.2.2 c hc)⟩, hs.2.2, ?_⟩
  exact hp (fun _ => 0)

theorem deletedCompetitor {k m n : ℕ} (hkm : k+1 ≤ m) (hkn : k ≤ n)
    (S : Set (Fin (n+1))) (b : Fin (n+1)) :
    ordinaryCompetitor (small (R:=Fin m) k S b) (ratio (k+1) m (n+1)) := by
  filter_upwards [ae_nonnegative m (n+1)] with a ha
  obtain ⟨s,hs,hp⟩ := deletedBase hkm hkn b a ha
  refine ⟨s,⟨⟨hs.1.1,hs.1.2.1,fun c hc => False.elim (hs.1.2.2 c hc)⟩,hs.2⟩,
    hs.1.2.2,?_⟩
  simpa only [ratio,boardTotal,Nat.cast_add,Nat.cast_one] using hp (fun _ => 0)

theorem physicalRecorded {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (S : Set (Fin n)) (z : ℂ) (d : ℕ) (ht : max z.re 0 * ratio k m n < 1) :
    let F := family (R:=Fin m) k S
    Tendsto (fun h => ∫ a, current d (recordedData F z d) h a ∂boardLaw m n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m n)) :=
  recordedBoardLimit _ z d (ratio_nonnegative _ _ _) (ratio_le_one hkm) ht
    (fullCompetitor hkm hkn S)

theorem physicalMixed {k m n : ℕ} (hkm : k+1 ≤ m) (hkn : k ≤ n)
    (S T : Set (Fin (n+1))) (b : Fin (n+1)) (z : ℂ) (d : ℕ)
    (ht : max z.re 0 * ratio (k+1) m (n+1) < 1) :
    let F := small (R:=Fin m) k S b
    let G := family (R:=Fin m) (k+1) T
    Tendsto (fun h => ∫ a, current d (mixedData F G z d) h a ∂boardLaw m (n+1)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes F G z d) a ∂boardLaw m (n+1))) :=
  mixedBoardLimit _ _ z d (ratio_nonnegative _ _ _) (ratio_le_one hkm) ht
    (deletedCompetitor hkm hkn S b) (fullCompetitor hkm (Nat.succ_le_succ hkn) T)

theorem stageRecorded {i k m n : ℕ} (hik : i ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    (S : Set (Fin (n-k+i))) (z : ℂ) (d : ℕ) (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := family (R:=Fin m) i S
    Tendsto (fun h => ∫ a, current d (recordedData F z d) h a ∂boardLaw m (n-k+i)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m (n-k+i))) :=
  physicalRecorded (hik.trans hkm) (by omega) S z d (stageTilt hik hkm hkn z hz)

theorem stageMixed {i k m n : ℕ} (hik : i+1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    (S T : Set (Fin (n-k+i+1))) (b : Fin (n-k+i+1)) (z : ℂ) (d : ℕ)
    (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := small (R:=Fin m) i S b
    let G := family (R:=Fin m) (i+1) T
    Tendsto (fun h => ∫ a, current d (mixedData F G z d) h a ∂boardLaw m (n-k+i+1)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes F G z d) a ∂boardLaw m (n-k+i+1))) :=
  physicalMixed (hik.trans hkm) (by omega) S T b z d (stageTilt hik hkm hkn z hz)

end WastlundGhostBoardStages

end

/- Source module: GhostOrdinaryDistinct -/
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostOrdinaryDistinct

open WastlundGhostStatistic WastlundGhostDeletion WastlundExponentialBoard

abbrev Board (m n : ℕ) := Fin m → Fin n → ℝ
abbrev Support (m n : ℕ) := Finset (Edge (Fin m) (Fin n))

def linearCost {m n : ℕ} (s : Support m n) : Board m n →ₗ[ℝ] ℝ where
  toFun a := amount a (fun _ => 0) s
  map_add' a b := by
    unfold amount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨o,j⟩ _
    cases o <;> simp
  map_smul' c a := by
    unfold amount
    change _ = c * ∑ e ∈ s, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨o,j⟩ _
    cases o <;> simp

private theorem indicator {m n : ℕ} (s : Support m n) (r : Fin m) (j : Fin n) :
    linearCost s (fun i c => if (some i,c) = (some r,j) then 1 else 0) =
      if (some r,j) ∈ s then 1 else 0 := by
  classical
  change (∑ e ∈ s, e.1.elim (0:ℝ)
    (fun i => if (some i,e.2) = (some r,j) then 1 else 0)) = _
  calc
    _ = ∑ e ∈ s, if (some r,j) = e then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      rintro ⟨o,c⟩ _
      cases o <;> simp [eq_comm]
    _ = _ := by simp

theorem boardAC (m n : ℕ) : boardLaw m n ≪ (volume : Measure (Board m n)) := by
  rw [boardDensity]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- Any two different ordinary physical supports tie on a zero-volume
hyperplane of the actual curried board; ghost costs play no role here. -/
theorem nullTie {m n : ℕ} (s t : Support m n) (hs : enabled (∅ : Set (Fin n)) s)
    (ht : enabled (∅ : Set (Fin n)) t) (hne : s ≠ t) :
    (volume : Measure (Board m n)) {a | linearCost s a = linearCost t a} = 0 := by
  classical
  let L := linearCost s - linearCost t
  have hk : L.ker ≠ ⊤ := by
    intro htop
    have heq (a : Board m n) : linearCost s a = linearCost t a := by
      have h : a ∈ L.ker := by rw [htop]; exact Submodule.mem_top
      exact sub_eq_zero.mp h
    apply hne
    ext e
    obtain ⟨o,j⟩ := e
    cases o with
    | none => exact ⟨fun h => (hs j h).elim,fun h => (ht j h).elim⟩
    | some r =>
      have h := heq (fun i c => if (some i,c) = (some r,j) then 1 else 0)
      rw [indicator,indicator] at h
      by_cases h₁ : (some r,j) ∈ s <;> by_cases h₂ : (some r,j) ∈ t <;>
        simp [h₁,h₂] at h ⊢
  have he : {a : Board m n | linearCost s a = linearCost t a} = (L.ker : Set (Board m n)) := by
    ext a; change _ ↔ linearCost s a-linearCost t a=0; exact sub_eq_zero.symm
  rw [he]; exact Measure.addHaar_submodule volume L.ker hk

theorem ordinaryDistinct (m n : ℕ) :
    ∀ᵐ a ∂boardLaw m n, ∀ s t : Support m n, enabled (∅ : Set (Fin n)) s →
      enabled (∅ : Set (Fin n)) t → ∀ x : Fin n → ℝ, amount a x s = amount a x t → s=t := by
  classical
  rw [ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro t
  by_cases hs : enabled (∅ : Set (Fin n)) s
  · by_cases ht : enabled (∅ : Set (Fin n)) t
    · by_cases he : s=t
      · exact Filter.Eventually.of_forall fun _ _ _ _ _ => he
      · have hz := boardAC m n (nullTie s t hs ht he)
        have hn : ∀ᵐ a ∂boardLaw m n, linearCost s a ≠ linearCost t a := by
          rw [ae_iff]; simpa using hz
        filter_upwards [hn] with a ha
        intro _ _ x h
        apply False.elim (ha _)
        calc
          linearCost s a = amount a x s :=
            samePrice ∅ a (fun _ => (0:ℝ)) x (fun _ h => h.elim) s hs
          _ = amount a x t := h
          _ = linearCost t a :=
            samePrice ∅ a x (fun _ => (0:ℝ)) (fun _ h => h.elim) t ht
    · exact Filter.Eventually.of_forall fun _ _ h => (ht h).elim
  · exact Filter.Eventually.of_forall fun _ h => (hs h).elim

end WastlundGhostOrdinaryDistinct

end

/- Source module: GhostActiveUniqueness -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostActiveUniqueness
open WastlundGhostOrdinaryDistinct WastlundGhostDeletion WastlundGhostStatistic
open WastlundGhostStatisticLimit WastlundGhostVolume WastlundExponentialBoard

variable {m n : ℕ}

def extend (S : Finset (Fin n)) (v : S → ℝ) (c : Fin n) : ℝ :=
  if h : c∈S then v ⟨c,h⟩ else 0

def linear (S : Finset (Fin n)) (s : Support m n) :
    (Board m n × (S → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := amount p.1 (extend S p.2) s
  map_add' p q := by
    unfold amount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨o,c⟩ _
    cases o with
    | none => by_cases h : c ∈ S <;> simp [extend,h]
    | some r => rfl
  map_smul' r p := by
    unfold amount
    change _ = r * ∑ e ∈ s, _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨o,c⟩ _
    cases o with
    | none => by_cases h : c ∈ S <;> simp [extend,h]
    | some r => rfl

def basis (S : Finset (Fin n)) (e : Edge (Fin m) (Fin n)) : Board m n × (S → ℝ) :=
  (fun r c => if (some r,c)=e then 1 else 0, fun c => if (none,c.val)=e then 1 else 0)

theorem atBasis (S : Finset (Fin n)) (s : Support m n) (hs : enabled (S:Set (Fin n)) s)
    (e : Edge (Fin m) (Fin n)) :
    linear S s (basis S e) = (if e∈s then (1:ℝ) else 0) := by
  classical
  change (∑ f ∈ s, f.1.elim (extend S (basis S e).2 f.2) (fun r => (basis S e).1 r f.2)) = _
  calc
    _ = ∑ f ∈ s, if e=f then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      rintro ⟨o,c⟩ hc
      cases o with
      | none =>
        have h : c ∈ S := hs c hc
        simp [extend,basis,h,eq_comm]
      | some r => simp [basis,eq_comm]
    _ = _ := by simp

theorem nullTie (S : Finset (Fin n)) (s t : Support m n)
    (hs : enabled (S:Set (Fin n)) s) (ht : enabled (S:Set (Fin n)) t) (hne : s≠t) :
    ((volume : Measure (Board m n)).prod (volume : Measure (S → ℝ))) {y | linear S s y = linear S t y}=0 := by
  classical
  let L := linear S s-linear S t
  have hk : L.ker ≠ ⊤ := by
    intro htop
    have he (y) : linear S s y = linear S t y := by
      have hy : y ∈ L.ker := by rw [htop]; exact Submodule.mem_top
      exact sub_eq_zero.mp hy
    apply hne
    ext e
    have h := he (basis S e)
    rw [atBasis S s hs,atBasis S t ht] at h
    by_cases h₁ : e ∈ s <;> by_cases h₂ : e ∈ t <;> simp [h₁,h₂] at h ⊢
  have he : {y | linear S s y = linear S t y} = (L.ker : Set (Board m n × (S → ℝ))) := by
    ext y
    change _ ↔ linear S s y-linear S t y=0
    exact sub_eq_zero.symm
  rw [he]
  letI hrow : (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).IsAddHaarMeasure
    infer_instance
  letI hboard : (volume : Measure (Board m n)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin m => (volume : Measure (Fin n → ℝ)))).IsAddHaarMeasure
    infer_instance
  letI hactive : (volume : Measure (S → ℝ)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : S => (volume : Measure ℝ))).IsAddHaarMeasure
    infer_instance
  letI hprod : ((volume : Measure (Board m n)).prod (volume : Measure (S → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.addHaar_submodule ((volume : Measure (Board m n)).prod (volume : Measure (S → ℝ))) L.ker hk

theorem sectionDistinct (S : Finset (Fin n)) :
    ∀ᵐ a ∂boardLaw m n, ∀ᵐ v : S → ℝ ∂volume,
      ∀ s t : Support m n, enabled (S:Set (Fin n)) s → enabled (S:Set (Fin n)) t →
      amount a (extend S v) s = amount a (extend S v) t → s=t := by
  classical
  have hac : (boardLaw m n).prod (volume : Measure (S → ℝ)) ≪ volume :=
    (boardAC m n).prod Measure.AbsolutelyContinuous.rfl
  have all : ∀ᵐ q ∂(boardLaw m n).prod (volume : Measure (S → ℝ)),
      ∀ s t : Support m n, enabled (S:Set (Fin n)) s → enabled (S:Set (Fin n)) t →
      amount q.1 (extend S q.2) s = amount q.1 (extend S q.2) t → s=t := by
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    intro t
    by_cases hs : enabled (S:Set (Fin n)) s
    · by_cases ht : enabled (S:Set (Fin n)) t
      · by_cases he : s=t
        · exact Filter.Eventually.of_forall (fun _ _ _ _ => he)
        · have hz := hac (nullTie S s t hs ht he)
          have h : ∀ᵐ p ∂(boardLaw m n).prod (volume : Measure (S → ℝ)), linear S s p ≠ linear S t p := by
            rw [ae_iff]; simpa using hz
          exact h.mono (fun p hp _ _ eq => (hp eq).elim)
      · exact Filter.Eventually.of_forall (fun _ _ h => (ht h).elim)
    · exact Filter.Eventually.of_forall (fun _ h => (hs h).elim)
  exact Measure.ae_ae_of_ae_prod (p:=fun q => ∀ s t : Support m n,
    enabled (S:Set (Fin n)) s → enabled (S:Set (Fin n)) t →
    amount q.1 (extend S q.2) s = amount q.1 (extend S q.2) t → s=t) all

theorem cubeWinners (S : Finset (Fin n)) (B : Board m n → ℝ) :
    ∀ᵐ a ∂boardLaw m n, ∀ᵐ v ∂(volume.restrict (cube (↥S) (B a))),
      ∀ F : Set (Support m n), F.Nonempty → (∀ s∈F, enabled (S:Set (Fin n)) s) →
        ∃ s, uniqueBest F a (fill S (B a) v) s := by
  classical
  filter_upwards [sectionDistinct (m:=m) S] with a ha
  filter_upwards [ae_restrict_of_ae ha] with v hv
  intro F hF hEnabled
  let x := fill S (B a) v
  let T := Finset.univ.filter (fun s => s∈F)
  have hT : T.Nonempty := by
    obtain ⟨s,hs⟩ := hF
    exact ⟨s,by simp [T,hs]⟩
  obtain ⟨s,hs,hmin⟩ := T.exists_min_image (amount a x) hT
  have hb : best F a x s := ⟨by simpa [T] using hs,fun t ht => hmin t (by simp [T,ht])⟩
  have eq (t) (ht : t∈F) : amount a (extend S v) t=amount a x t :=
    samePrice S a _ _ (fun c hc => by change c ∈ S at hc; simp [x,extend,fill,hc]) t (hEnabled _ ht)
  refine ⟨s,hb,?_⟩
  intro t ht
  apply hv t s (hEnabled _ ht.1) (hEnabled _ hb.1)
  rw [eq t ht.1,eq s hb.1]
  exact le_antisymm (ht.2 s hb.1) (hb.2 t ht.1)

end WastlundGhostActiveUniqueness

end

/- Source module: GhostPhysicalColumnEdge -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostPhysicalColumnEdge

open WastlundExponentialBoard WastlundGhostBoardSections WastlundGhostBoardLimit
open WastlundGhostBoardMoments WastlundGhostBoardMatchingLimit WastlundGhostBoardObservable
open WastlundGhostBoardStages WastlundGhostColumnEdgeSlice
open WastlundGhostColumnInsertCube WastlundGhostColumnAveraging
open WastlundGhostSwitch WastlundGhostDeletion WastlundGhostStatistic WastlundGhostStatisticLimit
open WastlundGhostMixed WastlundGhostVolume

variable {m c j : ℕ}

abbrev smallV (m c j d : ℕ) (b : Fin (c+1)) (z : ℂ) :=
  recordedCubes (small (R:=Fin m) j univ b) z d
abbrev fullV (m c j d : ℕ) (z : ℂ) :=
  recordedCubes (family (R:=Fin m) (j+1) univ) z d (n:=c+1)
abbrev mixedV (m c j d : ℕ) (b : Fin (c+1)) (z : ℂ) :=
  mixedCubes (small (R:=Fin m) j univ b) (family (j+1) univ) z d

theorem zeroTerm (b : Fin (c+1)) (S : Finset (Fin (c+1))) (hb : b∈S) (z : ℂ)
    (a : Board m (c+1)) :
    term (smallV m c j S.card b z) S a=0 ∧ term (mixedV m c j S.card b z) S a=0 := by
  constructor
  · unfold term smallV recordedCubes
    simp only [smallRestrict,smallAbsent j S b hb]
    simp
  · unfold term mixedV mixedCubes mixed
    simp only [smallRestrict,smallAbsent j S b hb,zero_mul]
    simp

theorem avoiding (hm : j+1 ≤ m) (hc : j ≤ c) (b : Fin (c+1)) (S : Finset (Fin (c+1)))
    (hb : b∉S) (z : ℂ) (ht : max z.re 0 * ratio (j+1) m (c+1) < 1) :
    avg (mixedV m c j S.card b z) S - avg (smallV m c j S.card b z) S =
      z * avg (fullV m c j (S.card+1) z) (insert b S) := by
  let q := ratio (j+1) m (c+1)
  have hq : 0 ≤ q := ratio_nonnegative _ _ _
  have hs := deletedCompetitor hm hc univ b
  have hl := fullCompetitor hm (Nat.succ_le_succ hc) (univ : Set (Fin (c+1)))
  have hM := mixedBounds _ _ z S.card hq hs hl
  have hS := recordedBounds _ z S.card hq hs
  have hL := recordedBounds _ z (S.card+1) hq hl
  unfold avg
  rw [←integral_sub (outerIntegrable hM ht S) (outerIntegrable hS ht S), ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [WastlundGhostActiveUniqueness.cubeWinners (m:=m) S boardTotal,
    innerIntegrable hM,innerIntegrable hS,innerIntegrable hL,hs,hl,
    ae_nonnegative m (c+1),ae_total_nonnegative m (c+1)] with a hau hmi hsi hli hsc hlc ha hB
  let B := boardTotal a
  let M := mixedV m c j S.card b z
  let D := smallV m c j S.card b z
  let L := fullV m c j (S.card+1) z
  change (∫ v in cube (↥S) B, M S (a,v)) - (∫ v in cube (↥S) B, D S (a,v)) =
    z*(∫ y in cube (↥(insert b S)) B,L (insert b S) (a,y))
  rw [←integral_sub (hmi S) (hsi S),←integral_const_mul,
    insertion S b hb B hB _ ((hli (insert b S)).const_mul z)]
  apply integral_congr_ae
  filter_upwards [hau,ae_restrict_mem (μ:=volume) (measurableSet_Icc :
      MeasurableSet (cube (↥S) B))] with v huv hv
  let x := fill S B v
  obtain ⟨s,hsm,hsn,hsp⟩ := hsc
  obtain ⟨l,hlm,hln,hlp⟩ := hlc
  have fS := feasibleEvery _ a s hsm hsn (q*B) hsp (S:Set (Fin (c+1))) x
  have fL := feasibleEvery _ a l hlm hln (q*B) hlp (S:Set (Fin (c+1))) x
  rw [smallRestrict] at fS
  rw [familyRestrict] at fL
  obtain ⟨s',hs',_⟩ := fS
  obtain ⟨l',hl',hcost⟩ := fL
  obtain ⟨p,hp⟩ := huv (small j (S : Set _) b) ⟨s',hs'⟩ (fun _ ht' => ht'.1.2.2)
  obtain ⟨u,hu⟩ := huv (family (j+1) (S : Set _)) ⟨l',hl'⟩ (fun _ ht' => ht'.2.2)
  have huB : amount a x u ≤ B := (hu.1.2 l' hl').trans (hcost.trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (ratio_le_one (n:=c+1) hm) hB))
  have H := slice j S b hb a x ha (fill_nonnegative hB S hv) p u hp hu B huB z
  simpa only [M,D,L,mixedV,smallV,fullV,mixedCubes,recordedCubes,smallRestrict,familyRestrict,
    fillJoin,x,B] using H.symm

theorem containing (b : Fin (c+1)) (S : Finset (Fin (c+1))) (hb : b∈S) (z : ℂ) :
    avg (mixedV m c j S.card b z) S - avg (smallV m c j S.card b z) S=0 := by
  unfold avg
  simp_rw [(zeroTerm (m:=m) (j:=j) b S hb z _).1,(zeroTerm (m:=m) (j:=j) b S hb z _).2]
  simp

end WastlundGhostPhysicalColumnEdge

end

/- Source module: GhostColumnShare -/
noncomputable section

open scoped BigOperators

namespace WastlundGhostColumnShare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contribution from the exact-size strata having j enabled. -/
def marked (r : ℕ) (a : Finset ι → ℂ) (j : ι) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset ι).powersetCard r, if j ∈ S then a S else 0

/-- Sum over distinguished columns: every enabled set is counted exactly r times. -/
theorem count (r : ℕ) (a : Finset ι → ℂ) :
    ∑ j, marked r a j =
      (r : ℂ) * ∑ S ∈ (Finset.univ : Finset ι).powersetCard r, a S := by
  classical
  unfold marked
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hc : S.card = r := (Finset.mem_powersetCard.mp hS).2
  simp [← Finset.sum_filter, hc, nsmul_eq_mul]

/-- Relabelling all columns transports the marked sum, using only invariance
of the averaged coefficients at the one degree used by the recurrence. -/
theorem relabel (r : ℕ) (a : Finset ι → ℂ) (e : ι ≃ ι)
    (ha : ∀ S : Finset ι, S.card = r → a (S.map e.toEmbedding) = a S) (j : ι) :
    marked r a j = marked r a (e j) := by
  classical
  unfold marked
  apply Finset.sum_bij (fun S _ => e.finsetCongr S)
  · intro S hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_map _).trans (Finset.mem_powersetCard.mp hS).2⟩
  · intro S _ T _ heq
    exact e.finsetCongr.injective heq
  · intro T hT
    refine ⟨e.symm.finsetCongr T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · exact (Finset.card_map _).trans (Finset.mem_powersetCard.mp hT).2
    · exact e.finsetCongr.apply_symm_apply T
  · intro S hS
    have h := ha S (Finset.mem_powersetCard.mp hS).2
    change (if j ∈ S then a S else 0) =
      if e j ∈ S.map e.toEmbedding then a (S.map e.toEmbedding) else 0
    simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply, h]

/-- For exchangeable averaged strata every fixed column has exactly r/n of
the full coefficient. The existence of j handles n>0 uniformly. -/
theorem fraction (r : ℕ) (a : Finset ι → ℂ)
    (ha : ∀ (e : ι ≃ ι) (S : Finset ι), S.card = r → a (S.map e.toEmbedding) = a S)
    (j : ι) :
    marked r a j = ((r : ℂ) / (Fintype.card ι : ℂ)) *
      ∑ S ∈ (Finset.univ : Finset ι).powersetCard r, a S := by
  classical
  have same (i : ι) : marked r a i = marked r a j := by
    simpa using relabel r a (Equiv.swap i j) (ha _) i
  have h : (Fintype.card ι : ℂ) * marked r a j =
      (r : ℂ) * ∑ S ∈ (Finset.univ : Finset ι).powersetCard r, a S := calc
    _ = ∑ _i : ι, marked r a j := by simp [nsmul_eq_mul]
    _ = ∑ i, marked r a i := Finset.sum_congr rfl (fun i _ => (same i).symm)
    _ = _ := count r a
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have hne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hne]
  linear_combination h

end WastlundGhostColumnShare

end

/- Source module: GhostColumnCount -/
noncomputable section
open scoped BigOperators

namespace WastlundGhostColumnCount
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem insertCount (d : ℕ) (b : C) (f : Finset C → ℂ) :
    (∑ S ∈ (Finset.univ : Finset C).powersetCard d,
      if b∉S then f (insert b S) else 0) =
      WastlundGhostColumnShare.marked (d+1) f b := by
  classical
  unfold WastlundGhostColumnShare.marked
  rw [←Finset.sum_filter,←Finset.sum_filter]
  apply Finset.sum_bij (fun S _ => insert b S)
  · intro S hS
    obtain ⟨hc,hb⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_insert_of_notMem hb,(Finset.mem_powersetCard.mp hc).2]⟩,Finset.mem_insert_self _ _⟩
  · intro S hS T hT he
    simpa only [Finset.erase_insert (Finset.mem_filter.mp hS).2,
      Finset.erase_insert (Finset.mem_filter.mp hT).2] using congrArg (fun E : Finset C => E.erase b) he
  · intro T hT
    obtain ⟨hc,hb⟩ := Finset.mem_filter.mp hT
    refine ⟨T.erase b,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,
      Finset.notMem_erase _ _⟩,Finset.insert_erase hb⟩
    rw [Finset.card_erase_of_mem hb,(Finset.mem_powersetCard.mp hc).2]
    simp
  · intro _ _
    rfl

theorem sumEdge (d : ℕ) (b : C) (z : ℂ) (M D L : Finset C → ℂ)
    (h : ∀ S : Finset C, S.card=d → M S-D S = if b∉S then z*L (insert b S) else 0) :
    (∑ S ∈ (Finset.univ : Finset C).powersetCard d,M S) -
    (∑ S ∈ (Finset.univ : Finset C).powersetCard d,D S) =
    z * WastlundGhostColumnShare.marked (d+1) L b := by
  classical
  rw [←Finset.sum_sub_distrib,←insertCount,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [h S (Finset.mem_powersetCard.mp hS).2]
  split_ifs <;> simp

end WastlundGhostColumnCount

end

/- Source module: GhostRelabel -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostRelabel
open WastlundGhostDeletion WastlundGhostStatistic WastlundGhostEdge

variable {R C : Type*} [Fintype R] [Fintype C]

def edge (e : C ≃ C) : (Option R × C) ≃ (Option R × C) := (Equiv.refl _).prodCongr e

def changeSupport (e : C ≃ C) : Finset (Option R × C) ≃ Finset (Option R × C) :=
  (edge e).finsetCongr

theorem transportPrice (e : C ≃ C) (w : R → C → ℝ) (x : C → ℝ) (s : Finset (Edge R C)) :
    amount (fun r c => w r (e.symm c)) (fun c => x (e.symm c)) (changeSupport e s) =
      amount w x s := by
  classical
  unfold amount
  change (∑ a ∈ s.map (edge e).toEmbedding, _) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  rintro ⟨o,c⟩ _
  cases o <;> simp [edge]

theorem transportLegal [DecidableEq R] [DecidableEq C] (e : C ≃ C) (s : Finset (Edge R C))
    (hs : Legal s) : Legal (changeSupport e s) := by
  classical
  constructor
  · intro a b ha hb hc
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (edge e) (hs.col hv hu (e.injective hc))
  · intro a b ha hb hn hr
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (edge e) (hs.row hv hu hn hr)

theorem transportGhosts (e : C ≃ C) (s : Finset (Edge R C)) :
    ghostColumns (changeSupport e s) = (ghostColumns s).map e.toEmbedding := by
  classical
  ext j
  change j ∈ ghostColumns (s.map (edge e).toEmbedding) ↔ _
  simp only [ghostColumns,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv]
  rfl

theorem transportBest (e : C ≃ C) (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (s : Finset (Edge R C)) :
    best (changeSupport e '' F) (fun r c => w r (e.symm c)) (fun c => x (e.symm c))
      (changeSupport e s) ↔ best F w x s := by
  constructor
  · rintro ⟨⟨a,ha,he⟩,hmin⟩
    have eq := (changeSupport e).injective he
    refine ⟨eq ▸ ha,fun t ht => ?_⟩
    simpa only [transportPrice] using hmin (changeSupport e t) ⟨t,ht,rfl⟩
  · rintro ⟨hs,hmin⟩
    refine ⟨⟨s,hs,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    simpa only [transportPrice] using hmin t ht

theorem transportUnique (e : C ≃ C) (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (s : Finset (Edge R C)) :
    uniqueBest (changeSupport e '' F) (fun r c => w r (e.symm c)) (fun c => x (e.symm c))
      (changeSupport e s) ↔ uniqueBest F w x s := by
  constructor
  · rintro ⟨hs,hu⟩
    refine ⟨(transportBest e F w x s).mp hs,fun t ht => ?_⟩
    exact (changeSupport e).injective (hu _ ((transportBest e F w x t).mpr ht))
  · rintro ⟨hs,hu⟩
    refine ⟨(transportBest e F w x s).mpr hs,fun t ht => ?_⟩
    obtain ⟨a,rfl⟩ := (changeSupport e).surjective t
    exact congrArg (changeSupport e) (hu a ((transportBest e F w x a).mp ht))

theorem transportRecorded (e : C ≃ C) (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) :
    recorded (changeSupport e '' F) (fun r c => w r (e.symm c)) (fun c => x (e.symm c)) z d =
      recorded F w x z d := by
  classical
  unfold recorded
  rw [← (changeSupport e).sum_comp]
  simp only [transportUnique,transportGhosts,Finset.card_map,transportPrice]

end WastlundGhostRelabel

end

/- Source module: GhostColumnSymmetry -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnSymmetry

open WastlundGhostStatistic WastlundGhostSwitch WastlundGhostDeletion WastlundGhostRelabel
open WastlundGhostStatisticLimit WastlundGhostColumnMeasure WastlundGhostColumnEdgeSlice
open WastlundGhostBoardSections
open WastlundGhostBoardMoments WastlundGhostVolume WastlundExponentialBoard

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def onSubset (e : C ≃ C) (S : Finset C) : S ≃ ↥(S.map e.toEmbedding) where
  toFun i := ⟨e i,Finset.mem_map.mpr ⟨i,i.property,rfl⟩⟩
  invFun j := ⟨e.symm j,Finset.mem_map_equiv.mp j.property⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

theorem fillTransport (e : C ≃ C) (S : Finset C) (B : ℝ) (v : S → ℝ) :
    fill (S.map e.toEmbedding) B (coord (onSubset e S) v) = fun j => fill S B v (e.symm j) := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [Equiv.symm_apply_apply]
  by_cases hi : i∈S
  · have hj : e i∈S.map e.toEmbedding := Finset.mem_map.mpr ⟨i,hi,rfl⟩
    simp only [fill,dif_pos hi,dif_pos hj]
    exact evalCoord (onSubset e S) v ⟨i,hi⟩
  · have hj : e i∉S.map e.toEmbedding := by simpa only [Finset.mem_map_equiv,Equiv.symm_apply_apply] using hi
    simp [fill,hi,hj]

theorem transportFamily (e : C ≃ C) (S : Finset C) (k : ℕ) :
    changeSupport (R:=R) e '' family k (S : Set C) =
      family k (↑(S.map e.toEmbedding) : Set C) := by
  classical
  have fwd (u : C ≃ C) (V : Finset C) (s : Finset (Edge R C)) (hs : s∈family k (V : Set C)) :
      changeSupport u s∈family k (↑(V.map u.toEmbedding) : Set C) := by
    refine ⟨transportLegal u s hs.1,(Finset.card_map _).trans hs.2.1,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := u.surjective j
    apply Finset.mem_map.mpr
    refine ⟨i,hs.2.2 i ?_,rfl⟩
    have hg : u i∈ghostColumns (changeSupport u s) := (ghostMem _ _).mpr hj
    rw [transportGhosts] at hg
    have hi : i∈ghostColumns s := by simpa only [Finset.mem_map_equiv,Equiv.symm_apply_apply] using hg
    exact (ghostMem _ _).mp hi
  apply Set.Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact fwd _ _ _ hs
  · intro t ht
    have hu := fwd e.symm (S.map e.toEmbedding) t ht
    have he : (S.map e.toEmbedding).map e.symm.toEmbedding=S := e.finsetCongr.symm_apply_apply S
    rw [he] at hu
    exact ⟨changeSupport e.symm t,hu,(changeSupport e).apply_symm_apply t⟩

variable {m n : ℕ}

def permBoard (e : Fin n ≃ Fin n) : Board m n ≃ᵐ Board m n :=
  MeasurableEquiv.piCongrRight (fun _ : Fin m => coord e)

theorem permBoard_apply (e : Fin n ≃ Fin n) (a : Board m n) :
    permBoard e a = fun r j => a r (e.symm j) := by
  funext r j
  obtain ⟨i,rfl⟩ := e.surjective j
  change coord e (a r) (e i) = a r (e.symm (e i))
  rw [Equiv.symm_apply_apply]
  exact evalCoord e (a r) i

theorem totalTransport (e : Fin n ≃ Fin n) (a : Board m n) :
    boardTotal (permBoard e a)=boardTotal a := by
  rw [permBoard_apply]
  exact Finset.sum_congr rfl fun r _ => Equiv.sum_comp e.symm (a r)

def raw (m n k d : ℕ) (z : ℂ) (S : Finset (Fin n)) :=
  ∫ a, (∫ v in cube (↥S) (boardTotal a),
    recorded (family (R:=Fin m) k univ ∩ {s | enabled (S : Set (Fin n)) s}) a
      (fill S (boardTotal a) v) z d) ∂boardLaw m n

theorem invariant (k d : ℕ) (z : ℂ) (e : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    raw m n k d z (S.map e.toEmbedding) = raw m n k d z S := by
  classical
  unfold raw
  have hb : (boardLaw m n).map (permBoard e) = boardLaw m n := (boardPreserving m n e).map_eq
  conv_lhs => rw [← hb, integral_map_equiv]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp only [totalTransport]
  rw [cubeReindex (onSubset e S)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp only [familyRestrict]
  rw [fillTransport,permBoard_apply,←transportFamily]
  exact transportRecorded e _ a _ z d

theorem share (k d : ℕ) (z : ℂ) (b : Fin n) :
    WastlundGhostColumnShare.marked d (raw m n k d z) b =
      ((d:ℂ)/(n:ℂ))*∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, raw m n k d z S := by
  simpa using WastlundGhostColumnShare.fraction d (raw m n k d z) (fun e S _ => invariant k d z e S) b

end WastlundGhostColumnSymmetry

end

/- Source module: GhostColumnEdge -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnEdge
open WastlundExponentialBoard WastlundGhostBoardLimit WastlundGhostBoardStages
open WastlundGhostColumnAveraging WastlundGhostPhysicalColumnEdge
open WastlundGhostBoardMatchingLimit WastlundGhostSwitch

theorem actual {m c j : ℕ} (hm : j+1 ≤ m) (hc : j ≤ c) (b : Fin (c+1)) (z : ℂ) (d : ℕ)
    (ht : max z.re 0 * ratio (j+1) m (c+1) < 1) :
    ((c+1:ℕ):ℂ)*(∫ a, cubeSum d (mixedV m c j d b z) a ∂boardLaw m (c+1)) =
    ((c+1:ℕ):ℂ)*(∫ a, cubeSum d (smallV m c j d b z) a ∂boardLaw m (c+1)) +
      ((d+1:ℕ):ℂ)*z*(∫ a,cubeSum (d+1) (fullV m c j (d+1) z) a ∂boardLaw m (c+1)) := by
  classical
  let M := mixedV m c j d b z
  let D := smallV m c j d b z
  let L := fullV m c j (d+1) z
  let K := (Finset.univ : Finset (Fin (c+1))).powersetCard d
  let K' := (Finset.univ : Finset (Fin (c+1))).powersetCard (d+1)
  have hsub (S : Finset (Fin (c+1))) (hS : S.card=d) :
      avg M S - avg D S = if b∉S then z*avg L (insert b S) else 0 := by
    subst d
    by_cases hb : b∈S
    · simpa only [hb,not_true_eq_false,if_false] using containing (m:=m) (j:=j) b S hb z
    · simpa only [hb,not_false_eq_true,if_true] using avoiding hm hc b S hb z ht
  have he := WastlundGhostColumnCount.sumEdge d b z (avg M) (avg D) (avg L) hsub
  have hshare : WastlundGhostColumnShare.marked (d+1) (avg L) b =
      (((d+1:ℕ):ℂ)/((c+1:ℕ):ℂ)) * ∑ S ∈ K',avg L S :=
    WastlundGhostColumnSymmetry.share (m:=m) (j+1) (d+1) z b
  rw [hshare] at he
  have hs := deletedCompetitor hm hc univ b
  have hl := fullCompetitor hm (Nat.succ_le_succ hc) (univ : Set (Fin (c+1)))
  have hq := ratio_nonnegative (j+1) m (c+1)
  change ((c+1:ℕ):ℂ)*(∫ a, cubeSum d M a ∂boardLaw m (c+1)) =
    ((c+1:ℕ):ℂ)*(∫ a,cubeSum d D a ∂boardLaw m (c+1)) +
      ((d+1:ℕ):ℂ)*z*(∫ a,cubeSum (d+1) L a ∂boardLaw m (c+1))
  rw [sumAverage (mixedBounds _ _ z d hq hs hl) ht,
    sumAverage (recordedBounds _ z d hq hs) ht,sumAverage (recordedBounds _ z (d+1) hq hl) ht]
  change ((c+1:ℕ):ℂ)*(∑ S ∈ K, avg M S) = ((c+1:ℕ):ℂ)*(∑ S ∈ K, avg D S) +
    ((d+1:ℕ):ℂ)*z*(∑ S ∈ K',avg L S)
  change (∑ S ∈ K,avg M S) - (∑ S ∈ K,avg D S) =
    z*((((d+1:ℕ):ℂ)/((c+1:ℕ):ℂ))*(∑ S ∈ K',avg L S)) at he
  have hne : ((c+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero c
  field_simp [hne] at he
  linear_combination he

end WastlundGhostColumnEdge

end

/- Source module: GhostDeletedSupports -/
noncomputable section

open Set
open scoped BigOperators

namespace WastlundGhostDeletedSupports

open WastlundGhostStatistic WastlundGhostSwitch WastlundGhostEdge WastlundGhostDeletion

variable {R C D : Type*} [Fintype R] [Fintype C] [Fintype D]

def edge (e : C ↪ D) : Edge R C ↪ Edge R D :=
  ⟨fun p => (p.1,e p.2), fun p q h =>
    Prod.ext (congrArg (fun u : Edge R D => u.1) h) (e.injective (congrArg (fun u : Edge R D => u.2) h))⟩

def push (e : C ↪ D) (s : Finset (Edge R C)) : Finset (Edge R D) := s.map (edge e)

theorem price (e : C ↪ D) (w : R → D → ℝ) (x : D → ℝ) (s : Finset (Edge R C)) :
    amount w x (push e s) = amount (fun r c => w r (e c)) (fun c => x (e c)) s := by
  unfold amount push
  rw [Finset.sum_map]
  rfl

theorem legal (e : C ↪ D) (s : Finset (Edge R C)) : Legal (push e s) ↔ Legal s := by
  constructor
  · intro h
    constructor
    · intro p q hp hq he
      exact (edge e).injective (h.col (Finset.mem_map_of_mem _ hp) (Finset.mem_map_of_mem _ hq)
        (congrArg e he))
    · intro p q hp hq hne he
      exact (edge e).injective (h.row (Finset.mem_map_of_mem _ hp) (Finset.mem_map_of_mem _ hq) hne he)
  · intro h
    constructor
    · intro p q hp hq he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hq
      exact congrArg (edge e) (h.col ha hb (e.injective he))
    · intro p q hp hq hne he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hq
      exact congrArg (edge e) (h.row ha hb hne he)

theorem ghosts (e : C ↪ D) (s : Finset (Edge R C)) :
    ghostColumns (push e s) = (ghostColumns s).map e := by
  classical
  ext j
  simp only [ghostColumns,Finset.mem_filter,Finset.mem_univ,true_and,push,Finset.mem_map]
  constructor
  · rintro ⟨⟨o,i⟩,hi,h⟩
    have ho : o=none := congrArg Prod.fst h
    subst o
    exact ⟨i,hi,congrArg Prod.snd h⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(none,i),hi,rfl⟩

theorem imageSmall [DecidableEq R] {n : ℕ} (k : ℕ) (b : Fin (n+1)) :
    (push b.succAboveEmb) '' (family (R:=R) k (univ : Set (Fin n))) = small k univ b := by
  classical
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨⟨(legal _ _).mpr hs.1,by simpa [push] using hs.2.1,fun _ _ => trivial⟩,?_⟩
    rintro _ he
    obtain ⟨⟨o,j⟩,_,rfl⟩ := Finset.mem_map.mp he
    exact b.succAbove_ne j
  · intro ht
    let s := Finset.univ.filter (fun p : Edge R (Fin n) => edge b.succAboveEmb p ∈ t)
    have he : push b.succAboveEmb s=t := by
      ext p
      constructor
      · rintro h
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
        exact (Finset.mem_filter.mp ha).2
      · intro h
        obtain ⟨o,j⟩ := p
        obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (ht.2 (o,j) h)
        exact Finset.mem_map.mpr ⟨(o,i),by simpa [s,edge] using h,rfl⟩
    refine ⟨s,⟨(legal _ _).mp (he.symm ▸ ht.1.1),?_,fun _ _ => trivial⟩,he⟩
    simpa [← he,push] using ht.1.2.1

theorem best_eq (e : C ↪ D) (F : Set (Finset (Edge R C))) (w : R → D → ℝ)
    (x : D → ℝ) (s : Finset (Edge R C)) :
    best (push e '' F) w x (push e s) ↔ best F (fun r c => w r (e c)) (fun c => x (e c)) s := by
  constructor
  · rintro ⟨⟨t,ht,he⟩,hmin⟩
    have h : t=s := Finset.map_injective (edge e) he
    refine ⟨h ▸ ht,fun q hq => ?_⟩
    simpa only [price] using hmin (push e q) ⟨q,hq,rfl⟩
  · rintro ⟨hs,hmin⟩
    refine ⟨⟨s,hs,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    simpa only [price] using hmin q hq

theorem unique_eq (e : C ↪ D) (F : Set (Finset (Edge R C))) (w : R → D → ℝ)
    (x : D → ℝ) (s : Finset (Edge R C)) :
    uniqueBest (push e '' F) w x (push e s) ↔ uniqueBest F (fun r c => w r (e c))
      (fun c => x (e c)) s := by
  constructor
  · rintro ⟨hs,hu⟩
    refine ⟨(best_eq _ _ _ _ _).mp hs,fun t ht => ?_⟩
    exact Finset.map_injective (edge e) (hu _ ((best_eq _ _ _ _ _).mpr ht))
  · rintro ⟨hs,hu⟩
    refine ⟨(best_eq _ _ _ _ _).mpr hs,fun v hv => ?_⟩
    obtain ⟨t,ht,he⟩ := hv.1
    subst v
    exact congrArg (push e) (hu t ((best_eq _ _ _ _ _).mp hv))

theorem recorded_eq (e : C ↪ D) (F : Set (Finset (Edge R C))) (w : R → D → ℝ)
    (x : D → ℝ) (z : ℂ) (d : ℕ) :
    recorded (push e '' F) w x z d = recorded F (fun r c => w r (e c)) (fun c => x (e c)) z d := by
  classical
  by_cases hw : ∃ s, uniqueBest F (fun r c => w r (e c)) (fun c => x (e c)) s ∧ (ghostColumns s).card=d
  · obtain ⟨s,hs,hd⟩ := hw
    have h := (unique_eq e F w x s).mpr hs
    rw [onWinner z h (by simpa [ghosts] using hd),onWinner z hs hd,price]
  · rw [absent z d hw]
    apply absent
    rintro ⟨v,hv,hc⟩
    obtain ⟨s,hs,he⟩ := hv.1.1
    subst v
    exact hw ⟨s,(unique_eq _ _ _ _ _).mp hv,by simpa [ghosts] using hc⟩

end WastlundGhostDeletedSupports

end

/- Source module: ExponentialMinimum -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace WastlundExponentialMinimum

variable {ι : Type*} [Fintype ι]

def firstTime (p : ℝ × (ι → ℝ)) : ℝ :=
  Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ (fun i : Option ι => i.elim p.1 p.2)

theorem lt_firstTime (p : ℝ × (ι → ℝ)) (x : ℝ) :
    x < firstTime p ↔ x < p.1 ∧ ∀ i, x < p.2 i := by
  classical
  refine (Finset.lt_inf'_iff (s := (Finset.univ : Finset (Option ι)))
    (f := fun i => i.elim p.1 p.2) (a := x) ⟨none, Finset.mem_univ _⟩).trans ?_
  constructor
  · intro h
    exact ⟨h none (Finset.mem_univ _), fun i => h (some i) (Finset.mem_univ _)⟩
  · rintro ⟨h₀, h⟩ i _
    cases i with
    | none => exact h₀
    | some i => exact h i

theorem measurableTime : Measurable (firstTime (ι := ι)) := by
  classical
  apply measurable_of_Ioi
  intro x
  have h : firstTime (ι := ι) ⁻¹' Ioi x = {p | x < p.1} ∩ {p | ∀ i, x < p.2 i} := by
    ext p
    exact lt_firstTime p x
  rw [h]
  refine (measurableSet_lt measurable_const measurable_fst).inter ?_
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    ((measurable_pi_apply i).comp measurable_snd)

abbrev raceLaw (a : ℝ) (r : ι → ℝ) : Measure (ℝ × (ι → ℝ)) :=
  (expMeasure a).prod (Measure.pi fun i => expMeasure (r i))

theorem law (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    (raceLaw a r).map firstTime = expMeasure (a+∑ i, r i) := by
  classical
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  have ht : 0 < a + ∑ i, r i := add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun i _ => (hr i).le)
  letI : IsProbabilityMeasure (expMeasure (a + ∑ i, r i)) := isProbabilityMeasure_expMeasure ht
  let μ := (raceLaw a r).map firstTime
  let ν := expMeasure (a + ∑ i, r i)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurableTime.aemeasurable
  have tail (x : ℝ) (hx : 0 ≤ x) : μ (Ioi x) = ν (Ioi x) := by
    change ((raceLaw a r).map firstTime) (Ioi x) = (expMeasure _) (Ioi x)
    rw [Measure.map_apply measurableTime measurableSet_Ioi]
    have h : firstTime (ι := ι) ⁻¹' Ioi x =
        (Ioi x) ×ˢ {v : ι → ℝ | ∀ i, x < v i} := by
      ext p
      exact lt_firstTime p x
    rw [h, raceLaw, Measure.prod_prod, WastlundExponentialRace.tail ha hx,
      WastlundExponentialRace.survive r hr hx, WastlundExponentialRace.tail ht hx,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have allTail (x : ℝ) : μ (Ioi x) = ν (Ioi x) := by
    by_cases hx : 0 ≤ x
    · exact tail x hx
    have h0 : ν (Ioi 0) = 1 := by simpa [ν] using WastlundExponentialRace.tail ht (le_refl (0:ℝ))
    have sub : Ioi (0:ℝ) ⊆ Ioi x := Ioi_subset_Ioi (le_of_not_ge hx)
    have hm0 : μ (Ioi 0) = 1 := (tail 0 (le_refl _)).trans h0
    have hm : μ (Ioi x) = 1 := le_antisymm prob_le_one (hm0.ge.trans (measure_mono sub))
    have hn : ν (Ioi x) = 1 := le_antisymm prob_le_one (h0.ge.trans (measure_mono sub))
    exact hm.trans hn.symm
  apply Measure.ext_of_Iic
  intro x
  change μ (Iic x) = ν (Iic x)
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _),
    measure_compl measurableSet_Ioi (measure_ne_top ν _), allTail]
  simp

theorem winningTime (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ((raceLaw a r).restrict {p | ∀ i, p.1 < p.2 i}).map firstTime =
      ENNReal.ofReal (a/(a+∑ i, r i)) • (raceLaw a r).map firstTime := by
  classical
  rw [law a ha r hr]
  ext s hs
  rw [Measure.map_apply measurableTime hs, Measure.restrict_apply (measurableTime hs), Measure.smul_apply]
  have he : (firstTime ⁻¹' s) ∩ {p : ℝ × (ι → ℝ) | ∀ i, p.1 < p.2 i} =
      {p | p.1 ∈ s ∧ ∀ i, p.1 < p.2 i} := by
    ext p
    by_cases hw : ∀ i, p.1 < p.2 i
    · have ht : firstTime p = p.1 := by
        apply le_antisymm
        · exact Finset.inf'_le _ (Finset.mem_univ (none : Option ι))
        · apply Finset.le_inf'
          intro i _
          cases i with
          | none => exact le_refl _
          | some i => exact (hw i).le
      simp [hw, ht]
    · simp [hw]
  rw [he]
  exact WastlundExponentialRace.winner a ha r hr s hs

theorem sliceWinner (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (s : Set ℝ) (hs : MeasurableSet s) :
    raceLaw a r {p | firstTime p ∈ s ∧ ∀ i, p.1 < p.2 i} =
      ENNReal.ofReal (a/(a+∑ i, r i)) * raceLaw a r (firstTime ⁻¹' s) := by
  have h := congrArg (fun m : Measure ℝ => m s) (winningTime a ha r hr)
  change raceLaw a r ((firstTime ⁻¹' s) ∩ {p | ∀ i, p.1 < p.2 i}) = _
  simpa only [Measure.map_apply measurableTime hs, Measure.restrict_apply (measurableTime hs),
    Measure.smul_apply, smul_eq_mul] using h

/-- A column's hidden winner retains its rate fraction on every event read
from its minimum and independent background data, including other columns. -/
theorem backgroundWinner {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (A : Set (Z × ℝ)) (hA : MeasurableSet A) :
    (μ.prod (raceLaw a r)) {p | (p.1,firstTime p.2) ∈ A ∧ ∀ i, p.2.1 < p.2.2 i} =
      ENNReal.ofReal (a/(a+∑ i, r i)) *
        (μ.prod (raceLaw a r)) {p | (p.1,firstTime p.2) ∈ A} := by
  classical
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  have hsel : MeasurableSet {p : Z × (ℝ × (ι → ℝ)) | (p.1, firstTime p.2) ∈ A} :=
    hA.preimage (measurable_fst.prodMk (measurableTime.comp measurable_snd))
  have hw : MeasurableSet {p : Z × (ℝ × (ι → ℝ)) | ∀ i, p.2.1 < p.2.2 i} := by
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_fst.comp measurable_snd)
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  change (μ.prod (raceLaw a r)) ({p | (p.1, firstTime p.2) ∈ A} ∩ {p | ∀ i, p.2.1 < p.2.2 i}) = _
  rw [Measure.prod_apply (hsel.inter hw), Measure.prod_apply hsel, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  have hs : MeasurableSet (Prod.mk y ⁻¹' A) := hA.preimage (measurable_const.prodMk measurable_id)
  exact sliceWinner a ha r hr (Prod.mk y ⁻¹' A) hs

end WastlundExponentialMinimum

end

/- Source module: AdaptiveRace -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace WastlundAdaptiveRace

open WastlundExponentialMinimum

variable {ι J : Type*} [Fintype ι] [Fintype J]

abbrev Board (ι J : Type*) := J → ℝ × (ι → ℝ)

def observations (v : Board ι J) : J → ℝ := fun j => firstTime (v j)

def wins (c : J) (v : Board ι J) : Prop := ∀ i, (v c).1 < (v c).2 i

theorem measurableObs : Measurable (observations (ι := ι) (J := J)) :=
  measurable_pi_iff.mpr fun j => measurableTime.comp (measurable_pi_apply j)

theorem measurableWin (c : J) : MeasurableSet {v : Board ι J | wins c v} := by
  unfold wins
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt
    (measurable_fst.comp (measurable_pi_apply c))
    ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply c)))

abbrev boardLaw (J : Type*) [Fintype J] (a : ℝ) (r : ι → ℝ) : Measure (Board ι J) :=
  Measure.pi fun _ => raceLaw a r

/-- Restricting the full clock board to one column's designated winner
multiplies the law of the entire vector of observed minima by its rate share. -/
theorem vectorWinner (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (c : J) :
    ((boardLaw J a r).restrict {v | wins c v}).map observations =
      ENNReal.ofReal (a/(a+∑ i, r i)) • (boardLaw J a r).map observations := by
  classical
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  let W (j : J) : Set (ℝ × (ι → ℝ)) := if j = c then {p | ∀ i, p.1 < p.2 i} else univ
  have setEq : {v : Board ι J | wins c v} = univ.pi W := by
    ext v
    change wins c v ↔ ∀ j ∈ (univ : Set J), v j ∈ W j
    constructor
    · intro hw j _
      by_cases hj : j = c
      · simpa [W, hj, wins] using hw
      · simp [W, hj]
    · intro h
      simpa [W, wins] using h c (mem_univ _)
  change ((Measure.pi fun _ : J => raceLaw a r).restrict _).map (fun v j => firstTime (v j)) =
    _ • (Measure.pi fun _ : J => raceLaw a r).map (fun v j => firstTime (v j))
  rw [setEq, Measure.restrict_pi_pi, Measure.pi_map_pi (fun _ => measurableTime.aemeasurable),
    Measure.pi_map_pi (fun _ => measurableTime.aemeasurable)]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  have per (j : J) : (((raceLaw a r).restrict (W j)).map firstTime) (s j) =
      (if j = c then ENNReal.ofReal (a/(a+∑ i, r i)) else 1) *
        ((raceLaw a r).map firstTime) (s j) := by
    by_cases hj : j = c
    · simp only [W, if_pos hj, winningTime a ha r hr, Measure.smul_apply, smul_eq_mul]
    · simp [W, hj]
  calc
    _ = (∏ j : J, if j = c then ENNReal.ofReal (a/(a+∑ i, r i)) else 1) *
        ∏ j : J, ((raceLaw a r).map firstTime) (s j) := by simp
    _ = _ := (Finset.prod_mul_distrib).symm
    _ = _ := Finset.prod_congr rfl fun j _ => (per j).symm


theorem vectorEvent (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (c : J)
    (A : Set (J → ℝ)) (hA : MeasurableSet A) :
    boardLaw J a r (observations ⁻¹' A ∩ {v | wins c v}) =
      ENNReal.ofReal (a/(a+∑ i, r i)) * boardLaw J a r (observations ⁻¹' A) := by
  have h := congrArg (fun m : Measure (J → ℝ) => m A) (vectorWinner a ha r hr c)
  simpa only [Measure.map_apply measurableObs hA, Measure.restrict_apply (measurableObs hA),
    Measure.smul_apply, smul_eq_mul] using h

theorem markedBackground {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (c : J)
    (A : Set (Z × (J → ℝ))) (hA : MeasurableSet A) :
    (μ.prod (boardLaw J a r))
      ({p | (p.1, observations p.2) ∈ A} ∩ {p | wins c p.2}) =
      ENNReal.ofReal (a/(a+∑ i, r i)) *
        (μ.prod (boardLaw J a r)) {p | (p.1, observations p.2) ∈ A} := by
  classical
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  have hsel : MeasurableSet {p : Z × Board ι J | (p.1, observations p.2) ∈ A} :=
    hA.preimage (measurable_fst.prodMk (measurableObs.comp measurable_snd))
  have hw : MeasurableSet {p : Z × Board ι J | wins c p.2} :=
    (measurableWin c).preimage measurable_snd
  rw [Measure.prod_apply (hsel.inter hw), Measure.prod_apply hsel,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  exact vectorEvent a ha r hr c (Prod.mk y ⁻¹' A)
    (hA.preimage (measurable_const.prodMk measurable_id))

/-- The added column may depend on all observed minima and the known rows. -/
theorem selectedWinner {Z : Type*} [MeasurableSpace Z] [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure Z)
    (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (select : Z × (J → ℝ) → J) (hselect : Measurable select)
    (A : Set (Z × (J → ℝ))) (hA : MeasurableSet A) :
    (μ.prod (boardLaw J a r))
      {p | (p.1, observations p.2) ∈ A ∧ wins (select (p.1, observations p.2)) p.2} =
      ENNReal.ofReal (a/(a+∑ i, r i)) *
        (μ.prod (boardLaw J a r)) {p | (p.1, observations p.2) ∈ A} := by
  classical
  let obs (p : Z × Board ι J) := (p.1, observations p.2)
  have hm : Measurable obs := measurable_fst.prodMk (measurableObs.comp measurable_snd)
  let S (c : J) := A ∩ select ⁻¹' {c}
  have hs (c : J) : MeasurableSet (S c) := hA.inter (hselect (measurableSet_singleton c))
  let B (c : J) := obs ⁻¹' S c
  let D (c : J) := B c ∩ {p | wins c p.2}
  have hb (c : J) : MeasurableSet (B c) := hm (hs c)
  have hd (c : J) : MeasurableSet (D c) := (hb c).inter ((measurableWin c).preimage measurable_snd)
  have db : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact hij (hi.2.symm.trans hj.2)
  have dd : Pairwise (fun i j => Disjoint (D i) (D j)) := fun i j hij =>
    (db hij).mono inter_subset_left inter_subset_left
  have eqB : {p | (p.1, observations p.2) ∈ A} = ⋃ c, B c := by
    ext p
    simp [B, S, obs]
  have eqD : {p | (p.1, observations p.2) ∈ A ∧ wins (select (p.1, observations p.2)) p.2} =
      ⋃ c, D c := by
    ext p
    simp [D, B, S, obs]
  rw [eqD, eqB, measure_iUnion dd hd, measure_iUnion db hb, tsum_fintype, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => markedBackground μ a ha r hr c (S c) (hs c)


/-- Completely observed test functions may weight the selected winning event. -/
theorem selectedLaw {Z : Type*} [MeasurableSpace Z] [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure Z)
    (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (select : Z × (J → ℝ) → J) (hselect : Measurable select) :
    (((μ.prod (boardLaw J a r)).restrict
      {p | wins (select (p.1, observations p.2)) p.2}).map
        (fun p => (p.1, observations p.2))) =
      ENNReal.ofReal (a/(a+∑ i, r i)) •
        (μ.prod (boardLaw J a r)).map (fun p => (p.1, observations p.2)) := by
  have ho : Measurable (fun p : Z × Board ι J => (p.1, observations p.2)) :=
    measurable_fst.prodMk (measurableObs.comp measurable_snd)
  ext A hA
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply ho hA, Measure.map_apply ho hA,
    Measure.restrict_apply (ho hA)]
  exact selectedWinner μ a ha r hr select hselect A hA

end WastlundAdaptiveRace

end

/- Source module: PhysicalUniqueness -/
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundPhysicalUniqueness

variable {E : Type*} [Fintype E]

def costMap (s : Finset E) : (E → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ e ∈ s, v e
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.mul_sum]

/-- Distinct physical edge sets tie only on a proper linear hyperplane. -/
theorem tieVolume (s t : Finset E) (hne : s ≠ t) :
    (volume : Measure (E → ℝ)) {v | ∑ e ∈ s, v e = ∑ e ∈ t, v e} = 0 := by
  classical
  let L := costMap s - costMap t
  have hk : L.ker ≠ ⊤ := by
    intro htop
    have heq (v : E → ℝ) : ∑ e ∈ s, v e = ∑ e ∈ t, v e := by
      have hv : v ∈ L.ker := by rw [htop]; exact Submodule.mem_top
      exact sub_eq_zero.mp hv
    apply hne
    ext e
    have hw := heq (fun j => if e=j then 1 else 0)
    by_cases hs : e ∈ s <;> by_cases ht : e ∈ t <;> simp [hs, ht] at hw ⊢
  have hs : {v : E → ℝ | ∑ e ∈ s, v e = ∑ e ∈ t, v e} = (L.ker : Set (E → ℝ)) := by
    ext v
    change _ ↔ (∑ e ∈ s, v e) - (∑ e ∈ t, v e) = 0
    exact sub_eq_zero.symm
  rw [hs]
  exact Measure.addHaar_submodule volume L.ker hk

theorem allDistinct (μ : Measure (E → ℝ)) (hac : μ ≪ volume) :
    ∀ᵐ v ∂μ, ∀ s t : Finset E, (∑ e ∈ s, v e) = ∑ e ∈ t, v e → s=t := by
  classical
  rw [ae_all_iff]
  intro s
  rw [ae_all_iff]
  intro t
  by_cases h : s=t
  · exact Filter.Eventually.of_forall (fun _ _ => h)
  · have hz := hac (tieVolume s t h)
    have ha : ∀ᵐ v ∂μ, (∑ e ∈ s, v e) ≠ ∑ e ∈ t, v e := by
      rw [ae_iff]
      simpa using hz
    exact ha.mono fun _ ht he => (ht he).elim

/-- Any fixed nonempty finite family of physical edge sets has a unique
minimum almost surely under an absolutely continuous cost law. -/
theorem uniqueMin (μ : Measure (E → ℝ)) (hac : μ ≪ volume)
    (S : Finset (Finset E)) (hS : S.Nonempty) :
    ∀ᵐ v ∂μ, ∃! s : Finset E, s ∈ S ∧
      ∀ t ∈ S, (∑ e ∈ s, v e) ≤ ∑ e ∈ t, v e := by
  classical
  filter_upwards [allDistinct μ hac] with v hv
  obtain ⟨s, hs, hmin⟩ := S.exists_min_image (fun s => ∑ e ∈ s, v e) hS
  refine ⟨s, ⟨hs, hmin⟩, ?_⟩
  intro t ht
  exact hv t s (le_antisymm (ht.2 s hs) (hmin t ht.1))

end WastlundPhysicalUniqueness

end

/- Source module: GhostPhysicalLaw -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostPhysicalLaw
open WastlundExponentialBoard WastlundExponentialMinimum WastlundAdaptiveRace

variable {E R C : Type*} [Fintype E] [Fintype R] [Fintype C]

lemma axisRate (a : ℝ) : expMeasure a =
    axis.withDensity (fun x => ENNReal.ofReal (a * Real.exp (-(a*x)))) := by
  change volume.withDensity (exponentialPDF a) = (volume.restrict (Ici (0:ℝ))).withDensity _
  rw [← withDensity_indicator measurableSet_Ici]
  congr 1
  funext x
  rw [exponentialPDF_eq]
  by_cases h : 0 ≤ x <;> simp [h, Set.mem_Ici]

lemma axisRateIntegrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x => a * Real.exp (-(a*x))) axis := by
  have h : IntegrableOn (fun x : ℝ => Real.exp ((-a) * x)) (Ici (0 : ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
  simpa [axis,IntegrableOn,neg_mul] using (h.const_mul a)

theorem density (a : E → ℝ) (ha : ∀ i, 0 < a i) :
    Measure.pi (fun i => expMeasure (a i)) =
      (Measure.pi (fun _ : E => axis)).withDensity
        (fun x => ENNReal.ofReal (∏ i, a i * Real.exp (-(a i*x i)))) := by
  classical
  letI (i : E) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  let f (i : E) (x : ℝ) := a i * Real.exp (-(a i*x))
  have hn (i : E) (x : ℝ) : 0 ≤ f i x := mul_nonneg (ha i).le (Real.exp_nonneg _)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hf : Integrable (fun x : E → ℝ => ∏ i, f i (x i))
      (Measure.pi (fun i => axis.restrict (s i))) :=
    Integrable.fintype_prod (fun i => (axisRateIntegrable _ (ha i)).restrict)
  have hnn (x : E → ℝ) : 0 ≤ ∏ i, f i (x i) := Finset.prod_nonneg fun i _ => hn i _
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hnn)]
  rw [integral_fintype_prod_eq_prod f]
  have hh (i : E) : expMeasure (a i) (s i) = ENNReal.ofReal (∫ x in s i, f i x ∂axis) := by
    rw [axisRate, withDensity_apply _ (hs i)]
    exact (ofReal_integral_eq_lintegral_ofReal (axisRateIntegrable _ (ha i)).restrict
      (Filter.Eventually.of_forall (hn i))).symm
  simp_rw [hh]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (hn i)

theorem flatAC (a : E → ℝ) (ha : ∀ i, 0 < a i) : Measure.pi (fun i => expMeasure (a i)) ≪ volume := by
  rw [density a ha]
  apply (withDensity_absolutelyContinuous _ _).trans
  change Measure.pi (fun _ : E => (volume : Measure ℝ).restrict (Ici 0)) ≪ _
  rw [← Measure.restrict_pi_pi]
  exact Measure.restrict_le_self.absolutelyContinuous

def flatten (v : Board R C) (e : Option R × C) : ℝ :=
  e.1.elim (v e.2).1 (v e.2).2

theorem measurableFlatten : Measurable (flatten (R := R) (C := C)) := by
  apply measurable_pi_iff.mpr
  rintro ⟨o,c⟩
  cases o with
  | none => exact measurable_fst.comp (measurable_pi_apply c)
  | some r => exact (measurable_pi_apply r).comp (measurable_snd.comp (measurable_pi_apply c))

theorem flattenLaw (a : ℝ) (ha : 0 < a) :
    MeasurePreserving (flatten (R := R) (C := C))
      (WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1))
      (Measure.pi fun e : Option R × C => expMeasure (e.1.elim a (fun _ => 1))) := by
  classical
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (e : Option R × C) : IsProbabilityMeasure (expMeasure (e.1.elim a (fun _ => 1))) :=
    isProbabilityMeasure_expMeasure (by cases e.1 <;> simp [ha])
  refine ⟨measurableFlatten, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurableFlatten (MeasurableSet.univ_pi hs)]
  let T (c : C) := (s (none,c)) ×ˢ (univ.pi fun r : R => s (some r,c))
  have hset : flatten ⁻¹' (univ.pi s) = univ.pi T := by
    ext v
    simp only [Set.mem_preimage, Set.mem_pi,Set.mem_univ,forall_true_left]
    constructor
    · intro h c
      exact ⟨h (none,c), fun r _ => h (some r,c)⟩
    · intro h
      rintro ⟨o,c⟩
      cases o with
      | none => exact (h c).1
      | some r => exact (h c).2 r (mem_univ _)
  rw [hset, WastlundAdaptiveRace.boardLaw, Measure.pi_pi]
  simp only [T, raceLaw, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib,
    Fintype.prod_prod_type, Fintype.prod_option, Option.elim_none, Option.elim_some]
  congr 1
  exact Finset.prod_comm

theorem actualDistinct (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      ∀ s t : Finset (Option R × C), (∑ e ∈ s, flatten v e) = ∑ e ∈ t, flatten v e → s=t := by
  have hr (e : Option R × C) : 0 < e.1.elim a (fun _ => (1:ℝ)) := by cases e.1 <;> simp [ha]
  have h := WastlundPhysicalUniqueness.allDistinct _ (flatAC _ hr)
  exact (flattenLaw (R := R) (C := C) a ha).quasiMeasurePreserving.ae h

end WastlundGhostPhysicalLaw

end

/- Source module: GhostBoardRegroup -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostBoardRegroup

open WastlundExponentialBoard WastlundGhostDisintegration

abbrev Raw (m n : ℕ) := (Fin m → Fin n → ℝ) × (Fin n → ℝ)
abbrev Columns (m n : ℕ) := WastlundAdaptiveRace.Board (Fin m) (Fin n)
abbrev Flat (m n : ℕ) := (Option (Fin m) × Fin n) → ℝ
abbrev rawLaw (m n : ℕ) (h : ℝ) := (boardLaw m n).prod (law (Fin n) h)
abbrev columnLaw (m n : ℕ) (h : ℝ) :=
  WastlundAdaptiveRace.boardLaw (Fin n) h (fun _ : Fin m => (1:ℝ))

def rawFlat {m n : ℕ} (p : Raw m n) (e : Option (Fin m) × Fin n) : ℝ :=
  e.1.elim (p.2 e.2) (fun r => p.1 r e.2)

def regroup (m n : ℕ) : Raw m n ≃ᵐ Columns m n where
  toFun p c := (p.2 c, fun r => p.1 r c)
  invFun v := (fun r c => (v c).2 r, fun c => (v c).1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun p : Raw m n => fun c : Fin n => (p.2 c,fun r : Fin m => p.1 r c))
    fun_prop
  measurable_invFun := by
    change Measurable (fun v : Columns m n => ((fun r : Fin m => fun c : Fin n => (v c).2 r),
      fun c : Fin n => (v c).1))
    fun_prop

def columnFlat (m n : ℕ) : Columns m n ≃ᵐ Flat m n where
  toFun := WastlundGhostPhysicalLaw.flatten
  invFun f c := (f (none,c), fun r => f (some r,c))
  left_inv _ := rfl
  right_inv f := by funext e; rcases e with ⟨o,c⟩; cases o <;> rfl
  measurable_toFun := WastlundGhostPhysicalLaw.measurableFlatten
  measurable_invFun := by
    change Measurable (fun f : Flat m n => fun c : Fin n =>
      (f (none,c),fun r : Fin m => f (some r,c)))
    fun_prop

theorem rawFlatLaw (m n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (@rawFlat m n) (rawLaw m n h)
      (Measure.pi fun e : Option (Fin m) × Fin n => expMeasure (e.1.elim h (fun _ => 1))) := by
  classical
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  letI (e : Option (Fin m) × Fin n) : IsProbabilityMeasure (expMeasure (e.1.elim h (fun _ => 1))) :=
    isProbabilityMeasure_expMeasure (by cases e.1 <;> simp [hh])
  have hm : Measurable (@rawFlat m n) := by
    apply measurable_pi_iff.mpr
    rintro ⟨o,c⟩
    cases o with
    | none => exact (measurable_pi_apply c).comp measurable_snd
    | some r => exact (measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_fst)
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let O := univ.pi (fun r : Fin m => univ.pi (fun c : Fin n => s (some r,c)))
  let G := univ.pi (fun c : Fin n => s (none,c))
  have he : rawFlat ⁻¹' (univ.pi s) = O ×ˢ G := by
    ext p
    change (∀ e ∈ (univ : Set (Option (Fin m) × Fin n)), rawFlat p e ∈ s e) ↔
      (∀ r ∈ univ, ∀ c ∈ univ, p.1 r c ∈ s (some r,c)) ∧ ∀ c ∈ univ, p.2 c ∈ s (none,c)
    simp only [Set.mem_univ,forall_true_left]
    constructor
    · intro hv
      exact ⟨fun r c => hv (some r,c), fun c => hv (none,c)⟩
    · rintro ⟨hO,hG⟩ ⟨o,c⟩
      cases o with
      | none => exact hG c
      | some r => exact hO r c
  rw [he, Measure.prod_prod]
  simp only [O,G,boardLaw,rowLaw,law,Measure.pi_pi,Fintype.prod_prod_type,
    Fintype.prod_option,Option.elim_none,Option.elim_some]
  ac_rfl

theorem regroupLaw (m n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (regroup m n) (rawLaw m n h) (columnLaw m n h) := by
  have hc : MeasurePreserving (columnFlat m n) (columnLaw m n h)
      (Measure.pi fun e : Option (Fin m) × Fin n => expMeasure (e.1.elim h (fun _ => 1))) :=
    WastlundGhostPhysicalLaw.flattenLaw h hh
  exact (MeasurePreserving.symm (columnFlat m n) hc).comp (rawFlatLaw m n hh)

theorem integralRegroup (m n : ℕ) {h : ℝ} (hh : 0 < h) (Y : Columns m n → ℂ) :
    (∫ p, Y (regroup m n p) ∂rawLaw m n h) = ∫ v, Y v ∂columnLaw m n h :=
  (regroupLaw m n hh).integral_comp' Y

end WastlundGhostBoardRegroup

end

/- Source module: GhostDeletedColumnLaw -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostDeletedColumnLaw
open WastlundGhostBoardRegroup WastlundGhostDeletedSupports WastlundGhostBoardObservable
open WastlundGhostStatistic WastlundGhostSwitch WastlundExponentialMinimum

variable {m n : ℕ}

/-- Forget a physical column, ordinary and distinguished clocks together. -/
def drop (b : Fin (n+1)) (v : Columns m (n+1)) : Columns m n := fun j => v (b.succAbove j)

theorem law (b : Fin (n+1)) {h : ℝ} (hh : 0<h) :
    MeasurePreserving (@drop m n b) (columnLaw m (n+1) h) (columnLaw m n h) := by
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := raceLaw h (fun _ : Fin m => (1:ℝ))
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) b
  have hp : MeasurePreserving Prod.snd (μ.prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin n => μ) := measurePreserving_snd
  exact hp.comp he

theorem observable (j : ℕ) (b : Fin (n+1)) (v : Columns m (n+1)) (z : ℂ) (d : ℕ) :
    recorded (small (R:=Fin m) j univ b) (fun r c => (v c).2 r) (fun c => (v c).1) z d =
    recorded (family (R:=Fin m) j (univ : Set (Fin n)))
      (fun r c => (drop b v c).2 r) (fun c => (drop b v c).1) z d := by
  rw [← imageSmall (R:=Fin m) j b]
  exact recorded_eq _ _ _ _ _ _

theorem integral (j : ℕ) (b : Fin (n+1)) {h : ℝ} (hh : 0<h) (z : ℂ) (d : ℕ) :
    (∫ v : Columns m (n+1), recorded (small (R:=Fin m) j univ b)
      (fun r c => (v c).2 r) (fun c => (v c).1) z d ∂columnLaw m (n+1) h) =
    ∫ v : Columns m n, recorded (family (R:=Fin m) j univ)
      (fun r c => (v c).2 r) (fun c => (v c).1) z d ∂columnLaw m n h := by
  let Y := fun v : Columns m n => recorded (family (R:=Fin m) j univ)
    (fun r c => (v c).2 r) (fun c => (v c).1) z d
  have hY : Measurable Y := jointRecorded
    (fun r c => (measurable_pi_apply r).comp (measurable_snd.comp (measurable_pi_apply c)))
    (fun c => measurable_fst.comp (measurable_pi_apply c)) _ _ _
  have hp := law (m:=m) b hh
  simp_rw [observable j b]
  change (∫ v, Y (drop b v) ∂columnLaw m (n+1) h) = ∫ v, Y v ∂columnLaw m n h
  calc
    _ = ∫ v, Y v ∂(columnLaw m (n+1) h).map (drop b) :=
      (integral_map hp.measurable.aemeasurable hY.aestronglyMeasurable).symm
    _ = _ := by rw [hp.map_eq]

end WastlundGhostDeletedColumnLaw

end

/- Source module: GhostRecurrenceLimit -/
noncomputable section

open Filter Set
open scoped Topology

namespace WastlundGhostRecurrenceLimit

def scaled (d : ℕ) (X : ℝ → ℂ) (h : ℝ) : ℂ := (h^d)⁻¹ • X h

/-- A new ghost adds one power of the rate; an ordinary winner preserves
the existing order. This passes the exact two race fractions to the limit. -/
theorem succLimit (d : ℕ) (G U V : ℝ → ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (u v : ℂ) (rel : ∀ h, 0 < h → G h = (h/(r+h)) • U h + (s/(s+h)) • V h)
    (hu : Tendsto (scaled d U) (𝓝[>] 0) (𝓝 u))
    (hv : Tendsto (scaled (d+1) V) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (scaled (d+1) G) (𝓝[>] 0) (𝓝 (r⁻¹ • u + v)) := by
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hplus (a : ℝ) : Tendsto (fun h : ℝ => a+h) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add h0
  have hl := (hplus r).inv₀ hr.ne'
  have ht : Tendsto (fun h : ℝ => s/(s+h)) (𝓝[>] 0) (𝓝 1) := by
    have hx := (tendsto_const_nhds (x := s)).div (hplus s) hs.ne'
    change Tendsto (fun h : ℝ => s/(s+h)) (𝓝[>] 0) (𝓝 (s/s)) at hx
    rwa [div_self hs.ne'] at hx
  have rhs : Tendsto (fun h => (r+h)⁻¹ • scaled d U h + (s/(s+h)) • scaled (d+1) V h)
      (𝓝[>] 0) (𝓝 (r⁻¹ • u + v)) := by
    simpa using (hl.smul hu).add (ht.smul hv)
  apply rhs.congr'
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hp] with h hh
  unfold scaled
  rw [rel h hh, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    field_simp [hh.ne', (add_pos hr hh).ne', pow_succ] <;> ring
  · congr 1
    ring

/-- At d=0 only an ordinary winner contributes; this handles the terminal
square without dividing by m-k. -/
theorem zeroLimit (G V : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (v : ℂ)
    (rel : ∀ h, 0 < h → G h = (s/(s+h)) • V h)
    (hv : Tendsto V (𝓝[>] 0) (𝓝 v)) : Tendsto G (𝓝[>] 0) (𝓝 v) := by
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hplus : Tendsto (fun h : ℝ => s+h) (𝓝[>] 0) (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).add h0
  have ht : Tendsto (fun h : ℝ => s/(s+h)) (𝓝[>] 0) (𝓝 1) := by
    have hx := (tendsto_const_nhds (x := s)).div hplus hs.ne'
    change Tendsto (fun h : ℝ => s/(s+h)) (𝓝[>] 0) (𝓝 (s/s)) at hx
    rwa [div_self hs.ne'] at hx
  have h : Tendsto (fun x => (s/(s+x)) • V x) (𝓝[>] 0) (𝓝 v) := by simpa using ht.smul hv
  apply h.congr'
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  exact hp.mono fun x hx => (rel x hx).symm

theorem raceCleared {r : ℝ} (hr : 0 < r) {f a b : ℂ}
    (h : f = r⁻¹ • a + b) : (r : ℂ)*f = a+(r:ℂ)*b := by
  rw [h, Complex.real_smul, Complex.ofReal_inv, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0), one_mul]

/-- Eliminate the two mixed truncated coefficients from the interior row. -/
theorem interior (r q t z f a b g j l : ℂ) (hr : r*f=a+r*b)
    (h₁ : q*a=q*g+t*z*f) (h₂ : q*b=q*j+(t+1)*z*l) :
    (r*q-t*z)*f = q*g + ((t+1)*r*z*l+r*q*j) := by
  linear_combination q*hr+h₁+r*h₂

theorem exterior (r q t z f a g : ℂ) (hr : r*f=a) (he : q*a=q*g+t*z*f) :
    (r*q-t*z)*f=q*g := by linear_combination q*hr+he

end WastlundGhostRecurrenceLimit

end

/- Source module: GhostBoardProduct -/
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardFubini

open WastlundGhostBoardSections WastlundGhostBoardLimit WastlundGhostBoardObservable
open WastlundGhostBoardMoments WastlundExponentialBoard WastlundGhostDisintegration
open WastlundGhostBoardMatchingLimit WastlundGhostBoardRegroup
open WastlundGhostStatistic WastlundGhostStatisticLimit WastlundGhostMixed WastlundGhostMixedLimit
open WastlundGhostRecurrenceLimit

variable {m n : ℕ}

theorem productIntegrable {t h : ℝ} (ht : t < 1) (hh : 0 < h) (Y : Raw m n → ℂ)
    (hY : Measurable Y) (hb : ∀ᵐ a ∂boardLaw m n, ∀ x : Fin n → ℝ,
      (∀ c, 0 ≤ x c) → ‖Y (a,x)‖ ≤ Real.exp (t * boardTotal a)) :
    Integrable Y (rawLaw m n h) := by
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  have hm : Measurable (fun a : Board m n => Real.exp (t * boardTotal a)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurableTotal m n))
  apply ((board_exp_integrable m n ht).comp_fst (law (Fin n) h)).mono' hY.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hY.norm (hm.comp measurable_fst))).2
  filter_upwards [hb] with a ha
  filter_upwards [WastlundGhostClassifier.ae_nonneg (ι := Fin n) hh] with x hx
  exact ha x hx

theorem recordedIntegrable (F : Family m n) (z : ℂ) (d : ℕ) {q h : ℝ}
    (hq : 0 ≤ q) (ht : max z.re 0 * q < 1) (hh : 0 < h) (hcomp : ordinaryCompetitor F q) :
    Integrable (recordedData F z d) (rawLaw m n h) := by
  apply productIntegrable ht hh _ (jointRecorded (fun r c => measurableBoardEntry r c)
    (fun c => (measurable_pi_apply c).comp measurable_snd) F z d)
  filter_upwards [hcomp,ae_nonnegative m n,ae_total_nonnegative m n] with a hC ha hB
  obtain ⟨s,hs,hn,hp⟩ := hC
  intro x hx
  obtain ⟨s',hs',hp'⟩ := feasibleEvery F a s hs hn _ hp univ x
  exact dominated F a x ha hx q _ hq hB ⟨s',hs'.1,hp'⟩ z d

theorem mixedIntegrable (F G : Family m n) (z : ℂ) (d : ℕ) {q h : ℝ}
    (hq : 0 ≤ q) (ht : max z.re 0 * q < 1) (hh : 0 < h)
    (hs : ordinaryCompetitor F q) (hl : ordinaryCompetitor G q) :
    Integrable (mixedData F G z d) (rawLaw m n h) := by
  apply productIntegrable ht hh _ (jointMixed (fun r c => measurableBoardEntry r c)
    (fun c => (measurable_pi_apply c).comp measurable_snd) F G z d)
  filter_upwards [hs,hl,ae_nonnegative m n,ae_total_nonnegative m n] with a hs' hl' ha hB
  obtain ⟨s,hs,hn,hp⟩ := hs'
  obtain ⟨l,hl,hn',hp'⟩ := hl'
  intro x hx
  obtain ⟨s',hs',hb⟩ := feasibleEvery F a s hs hn _ hp univ x
  obtain ⟨l',hl',hb'⟩ := feasibleEvery G a l hl hn' _ hp' univ x
  exact mixedBound F G a x ha hx q _ hq hB ⟨s',hs'.1,hb⟩ ⟨l',hl'.1,hb'⟩ z d

/-- Race-side integration of precisely the observable seen by the small-rate expansion. -/
def columnExpectation (Y : Raw m n → ℂ) (h : ℝ) : ℂ :=
  ∫ v, Y ((regroup m n).symm v) ∂columnLaw m n h

theorem columnScale (d : ℕ) (Y : Raw m n → ℂ) {h : ℝ} (hh : 0 < h)
    (hY : Integrable Y (rawLaw m n h)) :
    (∫ a, current d Y h a ∂boardLaw m n) = scaled d (columnExpectation Y) h := by
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  have hraw : (∫ p, Y p ∂rawLaw m n h) = columnExpectation Y h := by
    simpa only [columnExpectation, MeasurableEquiv.symm_apply_apply] using
      (integralRegroup m n hh (fun v => Y ((regroup m n).symm v)))
  unfold scaled
  rw [← hraw]
  change (∫ a, (h^d)⁻¹ • (∫ x, Y (a,x) ∂law (Fin n) h) ∂boardLaw m n) =
    (h^d)⁻¹ • ∫ p, Y p ∂(boardLaw m n).prod (law (Fin n) h)
  rw [integral_smul, integral_prod Y hY]

theorem recordedColumnLimit (F : Family m n) (z : ℂ) (d : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (ht : max z.re 0*q < 1) (hcomp : ordinaryCompetitor F q) :
    Tendsto (scaled d (columnExpectation (recordedData F z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m n)) := by
  apply (recordedBoardLimit F z d hq hq₁ ht hcomp).congr'
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  exact hpos.mono fun h hh => columnScale d _ hh (recordedIntegrable F z d hq ht hh hcomp)

theorem mixedColumnLimit (F G : Family m n) (z : ℂ) (d : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (ht : max z.re 0*q < 1)
    (hs : ordinaryCompetitor F q) (hl : ordinaryCompetitor G q) :
    Tendsto (scaled d (columnExpectation (mixedData F G z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes F G z d) a ∂boardLaw m n)) := by
  apply (mixedBoardLimit F G z d hq hq₁ ht hs hl).congr'
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  exact hpos.mono fun h hh => columnScale d _ hh (mixedIntegrable F G z d hq ht hh hs hl)

end WastlundGhostBoardFubini

end

/- Source module: GhostBoardFubini -/
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardFubini

open WastlundGhostBoardSections WastlundGhostBoardLimit WastlundGhostBoardObservable
open WastlundGhostBoardMoments WastlundExponentialBoard WastlundGhostDisintegration
open WastlundGhostBoardMatchingLimit WastlundGhostBoardRegroup WastlundGhostBoardStages
open WastlundGhostStatistic WastlundGhostStatisticLimit WastlundGhostMixed WastlundGhostMixedLimit
open WastlundGhostRecurrenceLimit WastlundGhostSwitch

variable {m n : ℕ}

theorem stageRecordedColumns {i k : ℕ} (hi : i ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (S : Set (Fin (n-k+i))) (z : ℂ) (d : ℕ) (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := family (R:=Fin m) i S
    Tendsto (scaled d (columnExpectation (recordedData F z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m (n-k+i))) :=
  recordedColumnLimit _ z d (ratio_nonnegative _ _ _) (ratio_le_one (hi.trans hm))
    (stageTilt hi hm hn z hz) (fullCompetitor (hi.trans hm) (by omega) S)

theorem stageMixedColumns {i k : ℕ} (hi : i+1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (S T : Set (Fin (n-k+i+1))) (b : Fin (n-k+i+1)) (z : ℂ) (d : ℕ)
    (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := small (R:=Fin m) i S b
    let G := family (R:=Fin m) (i+1) T
    Tendsto (scaled d (columnExpectation (mixedData F G z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes F G z d) a ∂boardLaw m (n-k+i+1))) :=
  mixedColumnLimit _ _ z d (ratio_nonnegative _ _ _) (ratio_le_one (hi.trans hm))
    (stageTilt hi hm hn z hz) (deletedCompetitor (hi.trans hm) (by omega) S b)
    (fullCompetitor (hi.trans hm) (by omega) T)

end WastlundGhostBoardFubini

end

/- Source module: GhostOrdinary -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostOrdinary

open WastlundGhostEdge WastlundGhostDeletion WastlundGhostPhysical

variable {R C : Type*} [DecidableEq R] [DecidableEq C]

lemma rowExists (s : Finset (Option R × C)) (hn : enabled (∅ : Set C) s) (e : s) :
    ∃ r, e.val.1 = some r := by
  rcases e with ⟨⟨o,c⟩,hc⟩
  cases o with
  | none => exact (hn c hc).elim
  | some r => exact ⟨r,rfl⟩

def ordinaryRows (s : Finset (Option R × C)) (hs : Legal s) (hn : enabled (∅ : Set C) s) : s ↪ R :=
  ⟨fun e => (rowExists s hn e).choose, by
    intro p q h
    have he := (rowExists s hn p).choose_spec.trans
      ((congrArg some h).trans (rowExists s hn q).choose_spec.symm)
    have hu : p.val.1 ≠ none := by rw [(rowExists s hn p).choose_spec]; simp
    exact Subtype.ext (hs.row p.property q.property hu he)⟩

theorem ordinaryValues (k : ℕ) (w : R → C → ℝ) (x : C → ℝ) :
    values k (fun e => e.1.elim (x e.2) (fun r => w r e.2)) (enabled (∅ : Set C)) =
      {v | ∃ (r : Fin k ↪ R) (c : Fin k ↪ C), v = ∑ i, w (r i) (c i)} := by
  classical
  ext v
  constructor
  · rintro ⟨s,hs,hn,hE,rfl⟩
    let E : Fin k ≃ ↥s := Fintype.equivOfCardEq (by simpa using hn.symm)
    let r := E.toEmbedding.trans (ordinaryRows s hs hE)
    let c := E.toEmbedding.trans (cols s hs)
    refine ⟨r,c,?_⟩
    have q (j : s) : j.val.1.elim (x j.val.2) (fun row => w row j.val.2) =
        w (ordinaryRows s hs hE j) (cols s hs j) := by
      rw [(rowExists s hE j).choose_spec]
      rfl
    calc
      _ = ∑ j : s, j.val.1.elim (x j.val.2) (fun row => w row j.val.2) :=
        (Finset.sum_attach s (fun e => e.1.elim (x e.2) (fun row => w row e.2))).symm
      _ = ∑ j : s, w (ordinaryRows s hs hE j) (cols s hs j) :=
        Finset.sum_congr rfl (fun j _ => q j)
      _ = _ := (Equiv.sum_comp E (fun j : s => w (ordinaryRows s hs hE j) (cols s hs j))).symm
  · rintro ⟨r,c,rfl⟩
    let lift : Fin k ↪ R ⊕ C := r.trans ⟨Sum.inl,Sum.inl_injective⟩
    have hresp : respects lift c := by
      intro i d e
      cases e
    have hE : enabled (∅ : Set C) (edges lift c) := by
      intro b hb
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hb
      have h₁ := congrArg Prod.fst hi
      change some (r i) = none at h₁
      cases h₁
    refine ⟨edges lift c,edges_legal lift c hresp,by simp [edgesCard],hE,?_⟩
    exact (price lift c w x).symm

theorem ordinaryMinimum (k m n : ℕ) (w : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    sInf (values k (fun e => e.1.elim (x e.2) (fun r => w r e.2)) (enabled (∅ : Set (Fin n)))) =
      sInf {v | ∃ (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n), v = ∑ i, w (r i) (c i)} :=
  congrArg sInf (ordinaryValues k w x)

end WastlundGhostOrdinary

end

/- Source module: GhostEmptyCube -/
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostEmptyCube

open WastlundGhostVolume

/-- Zero coordinates give a single configuration, independently of the cutoff. -/
theorem emptyCubeIntegral {J : Type*} [Fintype J] [IsEmpty J] (B : ℝ)
    (F : (J → ℝ) → ℂ) :
    (∫ x in cube J B, F x) = F (fun j => isEmptyElim j) := by
  classical
  let v : J → ℝ := fun j => isEmptyElim j
  have he : cube J B = univ := by
    apply eq_univ_of_forall
    intro x
    exact ⟨fun j => isEmptyElim j, fun j => isEmptyElim j⟩
  rw [he, Measure.restrict_univ]
  have hμ : (volume : Measure (J → ℝ)) = Measure.dirac v :=
    Measure.volume_pi_eq_dirac v
  rw [hμ, integral_dirac]

/-- At degree zero the full sum of stratum volumes is exactly the value on
the ordinary board. There are no geometric or rate prefactors. -/
theorem degreeZero {ι : Type*} [Fintype ι] (B : ℝ)
    (F : (S : Finset ι) → (S → ℝ) → ℂ) :
    (∑ S ∈ (Finset.univ : Finset ι).powersetCard 0, ∫ x in cube S B, F S x) =
      F ∅ (fun i => False.elim (Finset.notMem_empty i.val i.property)) := by
  classical
  simpa only [Finset.powersetCard_zero, Finset.sum_singleton] using
    (emptyCubeIntegral (J := (↑(∅ : Finset ι))) B (F ∅)).trans
      (congrArg (F ∅) (Subsingleton.elim _ _))

end WastlundGhostEmptyCube

end

/- Source module: GhostZeroEndpoint -/
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostZeroEndpoint

open WastlundExponentialBoard WastlundGhostOrdinaryDistinct WastlundGhostEdge
open WastlundGhostSwitch WastlundGhostDeletion WastlundGhostStatistic
open WastlundGhostStatisticLimit WastlundGhostEmptyCube WastlundGhostVolume

private theorem ghostMem {m n : ℕ} {s : Support m n} {j : Fin n} :
    j ∈ ghostColumns s ↔ (none,j) ∈ s := by
  classical
  simp [ghostColumns]

def minCost (k m n : ℕ) (a : Board m n) : ℝ :=
  sInf {v | ∃ (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n), v=∑ i, a (r i) (c i)}

theorem supportImage {k m n : ℕ} (a : Board m n) (x : Fin n → ℝ) :
    amount a x '' family k (∅ : Set (Fin n)) =
      {v | ∃ (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n), v=∑ i, a (r i) (c i)} := by
  rw [← WastlundGhostOrdinary.ordinaryValues k a x]
  ext v
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,hs.1,hs.2.1,hs.2.2,rfl⟩
  · rintro ⟨s,h₁,h₂,h₃,h₄⟩
    exact ⟨s,⟨h₁,h₂,h₃⟩,h₄.symm⟩

private theorem feasible {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    (family (R:=Fin m) k (∅ : Set (Fin n))).Nonempty := by
  let a : Board m n := fun _ _ => 0
  let x : Fin n → ℝ := fun _ => 0
  let r := Fin.castLEEmb hm
  let c := Fin.castLEEmb hn
  let q := ∑ i, a (r i) (c i)
  have h : q ∈ amount a x '' family k (∅ : Set (Fin n)) := by
    rw [supportImage]
    exact ⟨r,c,rfl⟩
  obtain ⟨s,hs,_⟩ := h
  exact ⟨s,hs⟩

/-- Under the actual iid ordinary law, the degree-zero recorded cost is
the registered minimum for every choice of irrelevant ghost prices. -/
theorem recordedOrdinary {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) :
    ∀ᵐ a ∂boardLaw m n, ∀ x : Fin n → ℝ,
      recorded (family k (∅ : Set (Fin n))) a x z 0 =
        Complex.exp (z*(minCost k m n a : ℂ)) := by
  classical
  filter_upwards [ordinaryDistinct m n] with a ha
  intro x
  let F := family (R:=Fin m) k (∅ : Set (Fin n))
  let T := Finset.univ.filter (fun s : Support m n => s∈F)
  have hT : T.Nonempty := by
    obtain ⟨s,hs⟩ := feasible hm hn
    exact ⟨s,by simpa [T,F] using hs⟩
  obtain ⟨s,hs,hmin⟩ := T.exists_min_image (amount a x) hT
  have hb : best F a x s := ⟨by simpa [T] using hs,
    fun t ht => hmin t (by simp [T,ht])⟩
  have hwin : uniqueBest F a x s := ⟨hb,fun t ht =>
    ha t s ht.1.2.2 hb.1.2.2 x (le_antisymm (ht.2 s hb.1) (hb.2 t ht.1))⟩
  have hghost : ghostColumns s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have h : (none,j) ∈ s := ghostMem.mp hj
    exact hb.1.2.2 j h
  have hinf : minCost k m n a = amount a x s := by
    unfold minCost
    rw [← supportImage (k:=k) a x]
    apply IsLeast.csInf_eq
    refine ⟨⟨s,hb.1,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hb.2 t ht
  rw [hinf]
  exact onWinner z hwin (by simp [hghost])

def zeroCoefficient {m n : ℕ} (k : ℕ) (a : Board m n) (B D : ℝ) (z : ℂ) : ℂ :=
  D • ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 0, ∫ v in cube (↥S) B,
    readValue ((family k (univ : Set (Fin n))) ∩ {s | enabled (S : Set (Fin n)) s})
      a z 0 D (fill S B v)

private theorem restrictEmpty {m n k : ℕ} :
    family (R:=Fin m) k (univ : Set (Fin n)) ∩
        {s | enabled (∅ : Set (Fin n)) s} = family k (∅ : Set (Fin n)) := by
  ext s
  constructor
  · rintro ⟨⟨hl,hc,_⟩,hn⟩
    exact ⟨hl,hc,hn⟩
  · rintro ⟨hl,hc,hn⟩
    exact ⟨⟨hl,hc,fun _ _ => trivial⟩,hn⟩

theorem zeroAE {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ)
    (B D : Board m n → ℝ) (hB : ∀ᵐ a ∂boardLaw m n, 0 ≤ B a)
    (hD : ∀ a, D a ≠ 0) :
    ∀ᵐ a ∂boardLaw m n, zeroCoefficient k a (B a) (D a) z =
      Complex.exp (z*(minCost k m n a:ℂ)) := by
  classical
  filter_upwards [recordedOrdinary hm hn z,hB] with a ha hb
  unfold zeroCoefficient
  rw [degreeZero]
  have he : ((↑(∅ : Finset (Fin n))) : Set (Fin n)) = ∅ := by simp
  rw [he, restrictEmpty]
  have hp (j : Fin n) : 0 ≤ fill (∅ : Finset (Fin n)) (B a)
      (fun i => False.elim (Finset.notMem_empty i.val i.property)) j := by
    simp [fill] <;> linarith
  unfold readValue
  rw [if_pos hp,smul_smul,mul_inv_cancel₀ (hD a),one_smul]
  exact ha _

/-- The unnormalized zero-stratum expectation is precisely the original
quadrant integral for minCost, with no recursion or ghost-rate hypotheses. -/
theorem registered {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ)
    (B D : Board m n → ℝ) (hB : ∀ᵐ a ∂boardLaw m n, 0 ≤ B a)
    (hD : ∀ a, D a ≠ 0) :
    (∫ a, zeroCoefficient k a (B a) (D a) z ∂boardLaw m n) =
      ∫ a : Board m n in {a | ∀ i j, 0 ≤ a i j},
        Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j : ℝ):ℂ)) :=
  (integral_congr_ae (zeroAE hm hn z B D hB hD)).trans (registeredIntegral m n _ z).symm

def rawCoefficient {m n : ℕ} (k : ℕ) (a : Board m n) (B : ℝ) (z : ℂ) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 0, ∫ v in cube (↥S) B,
    recorded ((family k (univ : Set (Fin n))) ∩ {s | enabled (S : Set (Fin n)) s})
      a (fill S B v) z 0

/-- After the board averaging removes its guards, no sign condition on the
cutoff and no normalizing constant are needed at degree zero. -/
theorem registeredRaw {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ)
    (B : Board m n → ℝ) :
    (∫ a, rawCoefficient k a (B a) z ∂boardLaw m n) =
      ∫ a : Board m n in {a | ∀ i j, 0 ≤ a i j},
        Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j : ℝ):ℂ)) := by
  apply Eq.trans _ (registeredIntegral m n (minCost k m n) z).symm
  apply integral_congr_ae
  filter_upwards [recordedOrdinary hm hn z] with a ha
  unfold rawCoefficient
  rw [degreeZero]
  have he : ((↑(∅ : Finset (Fin n))) : Set (Fin n)) = ∅ := by simp
  rw [he, restrictEmpty]
  exact ha _

end WastlundGhostZeroEndpoint

end

/- Source module: GhostRegisteredLimit -/
noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace WastlundGhostRegisteredLimit

open WastlundExponentialBoard WastlundGhostZeroEndpoint WastlundGhostOrdinaryDistinct
open WastlundGhostBoardMoments WastlundGhostBoardLimit WastlundGhostBoardMatchingLimit
open WastlundGhostSwitch

theorem coefficient_eq {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) :
    (∫ a, cubeSum 0 (recordedCubes (family k (univ : Set (Fin n))) z 0) a ∂boardLaw m n) =
    ∫ a : WastlundGhostOrdinaryDistinct.Board m n in {a | ∀ i j, 0 ≤ a i j},
      Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j : ℝ):ℂ)) :=
  registeredRaw hm hn z boardTotal

/-- For all parameters of the registered conjecture, letting the independent
ghost clock rate tend to zero recovers the literal quadrant integral. The
physical degree-zero limit has no assumed competitor or integrability input. -/
theorem registeredLimit {k m n : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    Tendsto (fun h => ∫ a, current 0 (recordedData (family k (univ : Set (Fin n))) z 0) h a
      ∂boardLaw m n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a : WastlundGhostOrdinaryDistinct.Board m n in {a | ∀ i j, 0 ≤ a i j},
        Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j : ℝ):ℂ)))) := by
  let q : ℝ := (k:ℝ)/((m:ℝ)*n)
  have hkr : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hmr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hmn : 0 < (m:ℝ)*n := mul_pos hmr (by linarith)
  have hq : 0 ≤ q := div_nonneg hkr.le hmn.le
  have hq₁ : q ≤ 1 := by
    apply (div_le_one hmn).mpr
    have h : (k:ℝ) ≤ m := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_left hnr hmr.le]
  have ht : max z.re 0*q < 1 := by
    have hr : max z.re 0 < ((m:ℝ)*n)/k :=
      max_lt (Complex.re_le_norm z |>.trans_lt hz) (div_pos hmn hkr)
    change max z.re 0*((k:ℝ)/((m:ℝ)*n)) < 1
    rw [← mul_div_assoc, div_lt_one hmn]
    exact (lt_div_iff₀ hkr).mp hr
  have hc : ordinaryCompetitor (family (R:=Fin m) k (univ : Set (Fin n))) q := by
    apply Filter.Eventually.of_forall
    intro a
    obtain ⟨s,hs,hp⟩ := WastlundGhostCompetitor.fullBase hm hn a
    exact ⟨s,⟨hs.1,hs.2.1, fun _ _ => trivial⟩,hs.2.2,hp (fun _ => 0)⟩
  have hfin := recordedBoardLimit (family (R:=Fin m) k (univ : Set (Fin n))) z 0 hq hq₁ ht hc
  rwa [coefficient_eq hm hn z] at hfin

end WastlundGhostRegisteredLimit

end

/- Source module: GhostTriangle -/
noncomputable section

namespace WastlundGhostTriangle

open WastlundGhostRecurrenceLimit

/-- Assemble the exact division-free triangle used in upstream R1. The
physical data are the full ghost-volume coefficient F and the mixed one A.
Only the range-d endpoint with no enough smaller edges uses the top zero. -/
theorem assemble (k m n : ℕ) (hkm : k ≤ m) (z : ℂ) (F A : ℕ → ℕ → ℂ)
    (hbase : F 0 0 = 1)
    (zero : ∀ i, 1 ≤ i → i ≤ k → F i 0 = A i 0)
    (top : ∀ i, 1 ≤ i → i ≤ k → A i i = 0)
    (race : ∀ i, 1 ≤ i → i ≤ k → ∀ t, 0 < t → t ≤ i →
      ((m-i+t : ℕ) : ℂ) * F i t = A i (t-1) + ((m-i+t : ℕ) : ℂ) * A i t)
    (edge : ∀ i, 1 ≤ i → i ≤ k → ∀ t, t < i →
      ((n-k+i : ℕ) : ℂ)*A i t =
        ((n-k+i : ℕ) : ℂ)*F (i-1) t + ((t+1 : ℕ) : ℂ)*z*F i (t+1)) :
    ∃ L : ℕ → ℕ → ℂ, L 0 0 = 1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
        (((m-j : ℕ) : ℂ)*((n-k+i : ℕ) : ℂ)-((i-j : ℕ) : ℂ)*z)*L i j =
          ((n-k+i : ℕ) : ℂ)*L (i-1) j +
            if j=0 then 0 else ((i-j+1 : ℕ) : ℂ)*((m-j : ℕ) : ℂ)*z*L i (j-1) +
              ((m-j : ℕ) : ℂ)*((n-k+i : ℕ) : ℂ)*L (i-1) (j-1)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k →
        ((n-k+i : ℕ) : ℂ)*L i i=z*L i (i-1)+((n-k+i : ℕ) : ℂ)*L (i-1) (i-1)) ∧
      L k k = F k 0 := by
  refine ⟨fun i j => F i (i-j), by simpa using hbase, ?_, ?_, by simp⟩
  · intro i hi hik j hj
    dsimp only
    have ht : 0 < i-j := by omega
    have hti : i-j ≤ i := Nat.sub_le _ _
    have hr := race i hi hik (i-j) ht hti
    have hrs : m-i+(i-j)=m-j := by omega
    rw [hrs] at hr
    have hd : i-j-1 < i := by omega
    have hlow := edge i hi hik (i-j-1) hd
    have hs : i-j-1+1=i-j := by omega
    rw [hs] at hlow
    by_cases hj0 : j=0
    · subst j
      simp only [Nat.sub_zero, if_true, add_zero] at hr hlow ⊢
      rw [top i hi hik, mul_zero, add_zero] at hr
      exact exterior _ _ _ _ _ _ _ hr hlow
    · have hjp : 0 < j := Nat.pos_of_ne_zero hj0
      have hlt : i-j < i := by omega
      have hhigh := edge i hi hik (i-j) hlt
      have hcast : ((i-j+1 : ℕ) : ℂ) = ((i-j : ℕ) : ℂ)+1 := by simp only [Nat.cast_add, Nat.cast_one]
      rw [hcast] at hhigh
      have res := interior _ _ _ _ _ _ _ _ _ _ hr hlow hhigh
      have idx₁ : i-1-j = i-j-1 := by omega
      have idx₂ : i-(j-1)=i-j+1 := by omega
      have idx₃ : i-1-(j-1)=i-j := by omega
      simpa only [if_neg hj0, idx₁, idx₂, idx₃, hcast] using res
  · intro i hi hik
    dsimp only
    rw [Nat.sub_self, zero i hi hik, Nat.sub_self]
    have he := edge i hi hik 0 (by omega)
    have hidx : i-(i-1)=1 := by omega
    rw [hidx]
    simpa [add_comm] using he

end WastlundGhostTriangle

end

/- Source module: GhostPhysicalTriangle -/
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostPhysicalTriangle

open WastlundExponentialBoard WastlundGhostZeroEndpoint
open WastlundGhostBoardLimit WastlundGhostBoardMatchingLimit WastlundGhostSwitch
open WastlundGhostRegisteredLimit

def coefficient (m n i d : ℕ) (z : ℂ) : ℂ :=
  ∫ a, cubeSum d (recordedCubes (family (R:=Fin m) i (univ : Set (Fin n))) z d) a ∂boardLaw m n

/-- The actual finite-volume full-matching coefficients filling the R1 array. -/
def F (k m n : ℕ) (z : ℂ) (i d : ℕ) : ℂ := coefficient m (n-k+i) i d z

def registeredIntegralValue (k m n : ℕ) (z : ℂ) : ℂ :=
  ∫ a : Fin m → Fin n → ℝ in {a | ∀ i j, 0 ≤ a i j},
    Complex.exp (z*(minCost k m n a:ℂ)-((∑ i,∑ j,a i j:ℝ):ℂ))

theorem minCost_zero (m n : ℕ) (a : Fin m → Fin n → ℝ) : minCost 0 m n a = 0 := by
  have he : {v : ℝ | ∃ (r : Fin 0 ↪ Fin m) (c : Fin 0 ↪ Fin n), v=∑ i, a (r i) (c i)} =
      {0} := by
    ext v
    constructor
    · rintro ⟨r,c,h⟩
      simpa using h
    · rintro rfl
      exact ⟨Fin.castLEEmb (Nat.zero_le m),Fin.castLEEmb (Nat.zero_le n),by simp⟩
  rw [minCost,he,csInf_singleton]

theorem base (k m n : ℕ) (z : ℂ) : F k m n z 0 0=1 := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold F coefficient
  rw [coefficient_eq (Nat.zero_le _) (Nat.zero_le _) z,
    registeredIntegral _ _ (minCost 0 _ _) z]
  simp [minCost_zero]

theorem terminal {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) :
    F k m n z k 0 = registeredIntegralValue k m n z := by
  unfold F
  rw [Nat.sub_add_cancel hn]
  exact coefficient_eq hm hn z

/-- The remaining physical identities are on one fixed, concretely defined
family of full volume coefficients. The base and registered endpoint are proved. -/
theorem assemble {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) (A : ℕ → ℕ → ℂ)
    (zero : ∀ i : ℕ, 1 ≤ i → i ≤ k → F k m n z i 0 = A i 0)
    (top : ∀ i : ℕ, 1 ≤ i → i ≤ k → A i i=0)
    (race : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ t : ℕ, 0 < t → t ≤ i →
      ((m-i+t : ℕ):ℂ)*F k m n z i t = A i (t-1)+((m-i+t : ℕ):ℂ)*A i t)
    (edge : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ t : ℕ, t < i →
      ((n-k+i : ℕ):ℂ)*A i t = ((n-k+i : ℕ):ℂ)*F k m n z (i-1) t +
      ((t+1 : ℕ):ℂ)*z*F k m n z i (t+1)) :
    ∃ L : ℕ → ℕ → ℂ, L 0 0=1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
        (((m-j : ℕ):ℂ)*((n-k+i : ℕ):ℂ)-((i-j : ℕ):ℂ)*z)*L i j =
          ((n-k+i : ℕ):ℂ)*L (i-1) j +
            if j=0 then 0 else ((i-j+1 : ℕ):ℂ)*((m-j : ℕ):ℂ)*z*L i (j-1) +
              ((m-j : ℕ):ℂ)*((n-k+i : ℕ):ℂ)*L (i-1) (j-1)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k →
        ((n-k+i : ℕ):ℂ)*L i i=z*L i (i-1)+((n-k+i : ℕ):ℂ)*L (i-1) (i-1)) ∧
      L k k=registeredIntegralValue k m n z := by
  obtain ⟨L,h₀,hr,hd,he⟩ := WastlundGhostTriangle.assemble k m n hm z (F k m n z) A
    (base k m n z) zero top race edge
  exact ⟨L,h₀,hr,hd,he.trans (terminal hm hn z)⟩

end WastlundGhostPhysicalTriangle

end

/- Source module: GhostDeletedProjection -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators

namespace WastlundGhostDeletedProjection
open WastlundExponentialBoard WastlundGhostBoardFubini WastlundGhostPhysicalTriangle
open WastlundGhostBoardMatchingLimit WastlundGhostBoardStages WastlundGhostBoardLimit
open WastlundGhostRecurrenceLimit WastlundGhostSwitch

/-- Compare positive-rate laws first, then take their common coefficient.
The truncation cube on the larger board depends on the deleted ordinary
column, so comparing the two truncation cubes pointwise would be wrong. -/
theorem stage {m n k j : ℕ} (hi : j+1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (b : Fin (n-k+j+1)) (z : ℂ) (hz : ‖z‖ < (m:ℝ)*n/k) (d : ℕ) :
    (∫ a, cubeSum d (recordedCubes (small (R:=Fin m) j univ b) z d) a
      ∂boardLaw m (n-k+j+1)) = coefficient m (n-k+j) j d z := by
  have hL := recordedColumnLimit (small (R:=Fin m) j univ b) z d
    (ratio_nonnegative (j+1) m (n-k+j+1)) (ratio_le_one (hi.trans hm))
    (stageTilt hi hm hn z hz) (deletedCompetitor (hi.trans hm) (by omega) univ b)
  have hS := stageRecordedColumns (show j≤k by omega) hm hn univ z d hz
  apply tendsto_nhds_unique _ hS
  apply hL.congr'
  have hp : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0<h := self_mem_nhdsWithin
  filter_upwards [hp] with h hh
  unfold scaled
  exact congrArg (fun y : ℂ => (h^d)⁻¹ • y)
    (WastlundGhostDeletedColumnLaw.integral j b hh z d)

end WastlundGhostDeletedProjection

end

/- Source module: GhostMixedEndpoints -/
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostMixedEndpoints

open WastlundExponentialBoard WastlundGhostBoardMatchingLimit WastlundGhostBoardLimit
open WastlundGhostEmptyCube WastlundGhostOrdinaryDistinct WastlundGhostStatistic
open WastlundGhostDeletion WastlundGhostMixed WastlundGhostSwitch

variable {m n : ℕ}

private theorem ghostMem {m n : ℕ} {s : Support m n} {j : Fin n} :
    j ∈ ghostColumns s ↔ (none,j) ∈ s := by
  classical
  simp [ghostColumns]

private def trim (F : Family m n) : Family m n :=
  F ∩ {s | enabled (∅ : Set (Fin n)) s}

private theorem winners (m n : ℕ) :
    ∀ᵐ a ∂boardLaw m n, ∀ F : Family m n, (trim F).Nonempty → ∀ x : Fin n → ℝ,
      ∃ s, uniqueBest (trim F) a x s ∧ (ghostColumns s).card=0 := by
  classical
  filter_upwards [ordinaryDistinct m n] with a ha
  intro F hn x
  let T := Finset.univ.filter (fun s => s∈trim F)
  have hT : T.Nonempty := by
    obtain ⟨s,hs⟩ := hn
    exact ⟨s,by simpa [T] using hs⟩
  obtain ⟨s,hs,hmin⟩ := T.exists_min_image (amount a x) hT
  have h : best (trim F) a x s := ⟨by simpa [T] using hs,
    fun t ht => hmin t (by simp [T,ht])⟩
  refine ⟨s,⟨h,fun t ht => ha t s ht.1.2 h.1.2 x (le_antisymm (ht.2 s h.1) (h.2 t ht.1))⟩,?_⟩
  have he : ghostColumns s=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact h.1.2 j (ghostMem.mp hj)
  simp [he]

/-- For any two ordinary-feasible physical families, the smaller optimum's
degree-zero indicator is one almost surely, independent of unused ghost costs. -/
theorem zero (J K : Family m n) (z : ℂ)
    (hJ : ∃ s ∈ J, enabled (∅ : Set (Fin n)) s) (hK : ∃ s ∈ K, enabled (∅ : Set (Fin n)) s) :
    (∫ a, cubeSum 0 (mixedCubes J K z 0) a ∂boardLaw m n) =
      ∫ a, cubeSum 0 (recordedCubes K z 0) a ∂boardLaw m n := by
  classical
  apply integral_congr_ae
  filter_upwards [winners m n] with a hu
  have htrim (F : Family m n) (h : ∃ s ∈ F, enabled (∅ : Set (Fin n)) s) : (trim F).Nonempty := by
    obtain ⟨s,hs,he⟩ := h
    exact ⟨s,hs,he⟩
  have hcost (x : Fin n → ℝ) : mixed (trim J) (trim K) a x z 0 = recorded (trim K) a x z 0 := by
    obtain ⟨s,hs,hsc⟩ := hu J (htrim J hJ) x
    obtain ⟨t,ht,htc⟩ := hu K (htrim K hK) x
    rw [mixed,onWinner 0 hs hsc,fullWinner _ _ _ z t ht,onWinner z ht htc]
    simp
  unfold cubeSum
  rw [degreeZero,degreeZero]
  simpa [mixedCubes,recordedCubes,trim] using hcost
    (WastlundGhostStatisticLimit.fill (∅ : Finset (Fin n)) (WastlundGhostBoardMoments.boardTotal a)
      (fun i => False.elim (Finset.notMem_empty i.val i.property)))

theorem ghostCard (s : Support m n) : (ghostColumns s).card ≤ s.card := by
  classical
  let g : ↥(ghostColumns s) → ↥s :=
    fun j => ⟨(none,j.val),ghostMem.mp j.property⟩
  have hi : Function.Injective g := by
    intro i j h
    exact Subtype.ext (congrArg (fun e : ↥s => e.val.2) h)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hi

/-- The marked smaller support cannot contain more ghost columns than its
whole cardinality. This is pointwise and needs no uniqueness assumption. -/
theorem beyond (J K : Family m n) (z : ℂ) (d : ℕ)
    (hJ : ∀ s ∈ J, s.card < d) (a : WastlundGhostOrdinaryDistinct.Board m n) :
    cubeSum d (mixedCubes J K z d) a = 0 := by
  classical
  unfold cubeSum
  apply Finset.sum_eq_zero
  intro S _
  have hf : (fun v : ↥S → ℝ => mixedCubes J K z d S (a,v)) = 0 := by
    funext v
    unfold mixedCubes mixed
    rw [absent 0 d]
    · simp
    · rintro ⟨s,hs,hc⟩
      have h : (ghostColumns s).card<d := (ghostCard s).trans_lt (hJ s hs.1.1.1)
      exact (ne_of_lt h) hc
  rw [hf]
  simp

theorem actualZero {i m n : ℕ} (hm : i+1 ≤ m) (hn : i ≤ n) (b : Fin (n+1)) (z : ℂ) :
    (∫ a, cubeSum 0 (mixedCubes (small (R:=Fin m) i univ b)
      (family (i+1) univ) z 0) a ∂boardLaw m (n+1)) =
    ∫ a, cubeSum 0 (recordedCubes (family (i+1) univ) z 0) a ∂boardLaw m (n+1) := by
  apply zero
  · obtain ⟨s, hs,_⟩ := WastlundGhostCompetitor.deletedBase hm hn b (fun _ _ => 0) (fun _ _ => le_rfl)
    exact ⟨s,⟨⟨hs.1.1,hs.1.2.1,fun _ _ => trivial⟩,hs.2⟩,hs.1.2.2⟩
  · obtain ⟨s,hs,_⟩ := WastlundGhostCompetitor.fullBase hm (Nat.succ_le_succ hn)
        (fun _ _ => 0)
    exact ⟨s,⟨hs.1,hs.2.1,fun _ _ => trivial⟩,hs.2.2⟩

theorem actualTop {i m n : ℕ} (b : Fin n) (z : ℂ) :
    (∫ a, cubeSum (i+1) (mixedCubes (small (R:=Fin m) i univ b)
      (family (i+1) univ) z (i+1)) a ∂boardLaw m n) = 0 := by
  have hz (a : WastlundGhostOrdinaryDistinct.Board m n) := beyond
    (small (R:=Fin m) i univ b) (family (i+1) univ) z (i+1)
    (fun s hs => by have h : s.card=i := hs.1.2.1; omega) a
  simp_rw [hz]
  simp

end WastlundGhostMixedEndpoints

end

/- Source module: GhostColumnAssembly -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnAssembly

open WastlundExponentialBoard WastlundGhostBoardLimit WastlundGhostBoardMatchingLimit
open WastlundGhostPhysicalTriangle WastlundGhostSwitch

def mixedCoefficient (m n j d : ℕ) (b : Fin n) (z : ℂ) : ℂ :=
  ∫ a, cubeSum d (mixedCubes (small (R:=Fin m) j univ b)
    (family (j+1) univ) z d) a ∂boardLaw m n

/-- At successor stage j+1, column zero is retained for ordinary edges in
the larger problem and is unavailable in the smaller problem. -/
def A (k m n : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | j+1, d => mixedCoefficient m (n-k+j+1) j d ⟨0, Nat.zero_lt_succ _⟩ z

theorem zero {k m n i : ℕ} (hm : k ≤ m) (hi : 1 ≤ i) (hik : i ≤ k) (z : ℂ) :
    F k m n z i 0 = A k m n z i 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact (WastlundGhostMixedEndpoints.actualZero (hik.trans hm) (by omega : j ≤ n-k+j)
    (⟨0, Nat.zero_lt_succ _⟩ : Fin (n-k+j+1)) z).symm

theorem top (k m n j : ℕ) (z : ℂ) : A k m n z (j+1) (j+1)=0 :=
  WastlundGhostMixedEndpoints.actualTop (m:=m) (⟨0,Nat.zero_lt_succ _⟩ : Fin (n-k+j+1)) z

end WastlundGhostColumnAssembly

end

/- Source module: GhostColumnStage -/
noncomputable section
namespace WastlundGhostColumnStage
open WastlundGhostPhysicalTriangle WastlundGhostColumnAssembly

/-- The physical column equation at all successor stages, with the erased
ordinary column projected out before taking the rate-zero limit. -/
theorem edge {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (z : ℂ) (hz : ‖z‖ < (m:ℝ)*n/k)
    (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) (d : ℕ) :
    ((n-k+i:ℕ):ℂ)*A k m n z i d =
      ((n-k+i:ℕ):ℂ)*F k m n z (i-1) d +
      ((d+1:ℕ):ℂ)*z*F k m n z i (d+1) := by
  cases i with
  | zero => omega
  | succ j =>
    let b : Fin (n-k+j+1) := ⟨0,Nat.zero_lt_succ _⟩
    have he := WastlundGhostColumnEdge.actual (hik.trans hm) (by omega : j ≤ n-k+j)
      b z d (WastlundGhostBoardStages.stageTilt hik hm hn z hz)
    rw [WastlundGhostDeletedProjection.stage hik hm hn b z hz d] at he
    exact he

end WastlundGhostColumnStage

end

/- Source module: GhostStageCoefficients -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace WastlundGhostStageCoefficients
open WastlundGhostBoardFubini WastlundGhostBoardMatchingLimit WastlundGhostSwitch
open WastlundGhostPhysicalTriangle WastlundGhostColumnAssembly WastlundGhostRecurrenceLimit

abbrev fullRate (m c i d : ℕ) (z : ℂ) : ℝ → ℂ :=
  columnExpectation (recordedData (family (R:=Fin m) i (univ : Set (Fin c))) z d)

abbrev mixedRate (m c j d : ℕ) (z : ℂ) : ℝ → ℂ :=
  columnExpectation (mixedData (small (R:=Fin m) j univ (⟨0,Nat.zero_lt_succ c⟩ : Fin (c+1)))
    (family (j+1) univ) z d)

/-- An identity about positive-rate expectations on a single actual board.
The finite-volume and integral limits are not assumptions here. -/
def atRate (m c j d : ℕ) (z : ℂ) : Prop :=
  let r := ((m-j+d : ℕ):ℝ)
  let s := ((m-j+d+1 : ℕ):ℝ)
  ∀ h : ℝ, 0 < h → fullRate m (c+1) (j+1) (d+1) z h =
    (h/(r+h)) • mixedRate m c j d z h + (s/(s+h)) • mixedRate m c j (d+1) z h

theorem toCoefficient {k m n j d : ℕ} (hi : j+1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) (hphys : atRate m (n-k+j) j d z) :
    ((m-(j+1)+(d+1):ℕ):ℂ)*F k m n z (j+1) (d+1) =
      A k m n z (j+1) d + ((m-(j+1)+(d+1):ℕ):ℂ)*A k m n z (j+1) (d+1) := by
  let r : ℝ := ((m-j+d:ℕ):ℝ)
  let s : ℝ := ((m-j+d+1:ℕ):ℝ)
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast (show 0 < m-j+d by omega)
  have hs : 0 < s := by dsimp only [s]; exact_mod_cast (show 0 < m-j+d+1 by omega)
  let b : Fin (n-k+j+1) := ⟨0,Nat.zero_lt_succ _⟩
  have hfull : Tendsto (scaled (d+1) (fullRate m (n-k+j+1) (j+1) (d+1) z))
      (𝓝[>] (0:ℝ)) (𝓝 (F k m n z (j+1) (d+1))) :=
    stageRecordedColumns hi hm hn univ z (d+1) hz
  have hmix (t : ℕ) : Tendsto (scaled t (mixedRate m (n-k+j) j t z))
      (𝓝[>] (0:ℝ)) (𝓝 (A k m n z (j+1) t)) :=
    stageMixedColumns hi hm hn univ univ b z t hz
  have hboth := succLimit d (fullRate m (n-k+j+1) (j+1) (d+1) z)
    (mixedRate m (n-k+j) j d z) (mixedRate m (n-k+j) j (d+1) z)
    hr hs (A k m n z (j+1) d) (A k m n z (j+1) (d+1)) hphys (hmix d) (hmix (d+1))
  have e := raceCleared hr (tendsto_nhds_unique hfull hboth)
  have hr' : (r:ℂ) = ((m-j+d:ℕ):ℂ) := by dsimp only [r]; norm_cast
  rw [hr'] at e
  have ix : m-(j+1)+(d+1)=m-j+d := by omega
  simpa only [ix] using e

end WastlundGhostStageCoefficients

end

/- Source module: GhostH1Assembly -/
noncomputable section
namespace WastlundGhostH1Assembly
open WastlundGhostPhysicalTriangle WastlundGhostColumnAssembly WastlundGhostStageCoefficients

/-- Definitionally the catalog’s integral of the minimum matching cost. -/
abbrev momentGF := registeredIntegralValue

/-- Literal H1 of proposed reduction #172896, blob 2179c94aa0dc5e15c9e902b785911eceafad4a45. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 2 ≤ k → k ≤ m → k ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∃ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) ∧
        L k k = momentGF k m n z

/-- Only the full positive-rate partition remains at this interface. Both
rate-zero limits and the marked-column and endpoint identities are proved. -/
def rateLaw : Prop :=
  ∀ k m n : ℕ, 2 ≤ k → k ≤ m → k ≤ n → ∀ z : ℂ, ‖z‖ < ((m:ℝ)*n)/k →
    ∀ j d : ℕ, j+1 ≤ k → d ≤ j → atRate m (n-k+j) j d z

theorem fromRates (physical : rateLaw) : H1 := by
  intro k m n hk hm hn z hz
  apply WastlundGhostPhysicalTriangle.assemble hm hn z (A k m n z)
  · exact fun i hi hik => WastlundGhostColumnAssembly.zero hm hi hik z
  · intro i hi hik
    cases i with
    | zero => omega
    | succ j => exact WastlundGhostColumnAssembly.top k m n j z
  · intro i hi hik t ht hti
    cases i with
    | zero => omega
    | succ j =>
      cases t with
      | zero => omega
      | succ d =>
        exact toCoefficient hik hm hn z hz (physical k m n hk hm hn z hz j d hik (by omega))
  · exact fun i hi hik t _ => WastlundGhostColumnStage.edge hm hn z hz i hi hik t

end WastlundGhostH1Assembly

end

/- Source module: GhostLevelWeights -/
noncomputable section
open Set
open scoped Classical
namespace WastlundGhostFixedRace

open WastlundGhostStatistic WastlundGhostDeletion WastlundAdaptiveRace
variable {R C : Type*} [Fintype R] [Fintype C]

def raw (p : Finset (Edge R C)) (F H : Set (Finset (Edge R C))) (z : ℂ) (v : Board R C) : ℂ :=
  if best F (fun r j => (v j).2 r) (fun j => (v j).1) p then
    WastlundGhostMixed.fullValue H (fun r j => (v j).2 r) (fun j => (v j).1) z else 0

def increment (p : Finset (Edge R C)) (F H : Set (Finset (Edge R C))) (z : ℂ)
    (v : Board R C) : ℂ :=
  if best F (fun r j => (v j).2 r) (fun j => (v j).1) p then
    recorded H (fun r j => (v j).2 r) (fun j => (v j).1) z ((ghostColumns p).card+1) else 0

end WastlundGhostFixedRace

end

/- Source module: MatchingExchange -/
noncomputable section

open Set
open scoped BigOperators

namespace WastlundMatchingExchange

variable {I R : Type*}

def orbitSetoid (f : I → I) : Setoid I where
  r a b := ∃ p q : ℕ, f^[p] a = f^[q] b
  iseqv := {
    refl := fun _ => ⟨0, 0, rfl⟩
    symm := by rintro a b ⟨p, q, h⟩; exact ⟨q, p, h.symm⟩
    trans := by
      rintro a b c ⟨p, q, h⟩ ⟨r, s, g⟩
      refine ⟨r+p, q+s, ?_⟩
      calc
        f^[r+p] a = f^[r] (f^[p] a) := Function.iterate_add_apply _ _ _ _
        _ = f^[r] (f^[q] b) := congrArg _ h
        _ = f^[q] (f^[r] b) := by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
        _ = f^[q] (f^[s] c) := congrArg _ g
        _ = f^[q+s] c := (Function.iterate_add_apply _ _ _ _).symm }

def successor (old new : I ↪ R) (c : I) : I := by
  classical
  exact if h : ∃ d, old d = new c then h.choose else c

theorem next_of_row (old new : I ↪ R) {c d : I} (h : old d = new c) :
    successor old new c = d := by
  classical
  have hex : ∃ t, old t = new c := ⟨d,h⟩
  simpa only [successor, dif_pos hex] using old.injective (hex.choose_spec.trans h.symm)

theorem next_missing (old new : I ↪ R) {c : I} (h : new c ∉ range old) :
    successor old new c = c := by
  classical
  have hn : ¬ ∃ d, old d = new c := h
  simp [successor, hn]

abbrev Block (old new : I ↪ R) := Quotient (orbitSetoid (successor old new))
abbrev blockOf (old new : I ↪ R) (c : I) : Block old new := Quotient.mk _ c

theorem shared_block (old new : I ↪ R) {c d : I} (h : old d = new c) :
    blockOf old new c = blockOf old new d := by
  apply Quotient.sound
  exact ⟨1,0,by simpa using next_of_row old new h⟩

theorem missing_unique (old new : I ↪ R) {a b : I}
    (ha : new a ∉ range old) (hb : new b ∉ range old)
    (h : blockOf old new a = blockOf old new b) : a = b := by
  obtain ⟨p, q, he⟩ := Quotient.exact h
  have hfix (n : ℕ) (c : I) (hc : successor old new c = c) : (successor old new)^[n] c = c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hc, ih]
  rw [hfix p a (next_missing old new ha), hfix q b (next_missing old new hb)] at he
  exact he

def flip (old new : I ↪ R) (b : Block old new) : I ↪ R := by
  classical
  refine ⟨fun c => if blockOf old new c = b then new c else old c, ?_⟩
  intro x y he
  by_cases hx : blockOf old new x = b <;> by_cases hy : blockOf old new y = b
  · exact new.injective (by simpa [hx,hy] using he)
  · have hm : new x = old y := by simpa [hx,hy] using he
    exact (hy ((shared_block old new hm.symm).symm.trans hx)).elim
  · have hm : old x = new y := by simpa [hx,hy] using he
    exact (hx ((shared_block old new hm).symm.trans hy)).elim
  · exact old.injective (by simpa [hx,hy] using he)

@[simp] theorem flip_on (old new : I ↪ R) (b : Block old new) (c : I)
    (h : blockOf old new c = b) : flip old new b c = new c := by
  classical
  change (if blockOf old new c = b then new c else old c) = new c
  exact if_pos h

@[simp] theorem flip_off (old new : I ↪ R) (b : Block old new) (c : I)
    (h : blockOf old new c ≠ b) : flip old new b c = old c := by
  classical
  change (if blockOf old new c = b then new c else old c) = old c
  exact if_neg h

theorem flip_common (old new : I ↪ R) (b : Block old new) :
    range old ∩ range new ⊆ range (flip old new b) := by
  classical
  rintro _ ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩
  have hcd := shared_block old new hd.symm
  by_cases hc : blockOf old new c = b
  · refine ⟨d, ?_⟩
    simpa [hcd.trans hc] using hd
  · exact ⟨c, by simp [hc]⟩

theorem flip_one_new (old new : I ↪ R) (b : Block old new) {c d : I}
    (hc : flip old new b c ∉ range old) (hd : flip old new b d ∉ range old) : c = d := by
  classical
  have hx (a : I) (ha : flip old new b a ∉ range old) : blockOf old new a = b := by
    by_contra hn
    exact ha ⟨a,by simp [hn]⟩
  have c' := hx c hc
  have d' := hx d hd
  apply missing_unique old new (by simpa [c'] using hc) (by simpa [d'] using hd)
  exact c'.trans d'.symm

/-- An actual improvement of complete column assignments can be realized by
one block. All commonly used rows remain used and at most one new row enters. -/
theorem improvingExchange [Fintype I] (old new : I ↪ R) (cost : I → R → ℝ)
    (less : ∑ c, cost c (new c) < ∑ c, cost c (old c)) :
    ∃ b : Block old new, (∑ c, cost c (flip old new b c)) < ∑ c, cost c (old c) ∧
      range old ∩ range new ⊆ range (flip old new b) ∧
      ∀ c d, flip old new b c ∉ range old → flip old new b d ∉ range old → c = d := by
  classical
  letI : Fintype (Block old new) := Fintype.ofFinite _
  let d := fun c => cost c (new c) - cost c (old c)
  have total : (∑ b : Block old new, ∑ c, if blockOf old new c = b then d c else 0) =
      ∑ c, d c := by rw [Finset.sum_comm]; simp
  have neg : (∑ c, d c) < 0 := by simpa [d, Finset.sum_sub_distrib] using sub_neg.mpr less
  obtain ⟨b, hb⟩ : ∃ b : Block old new,
      (∑ c, if blockOf old new c = b then d c else 0) < 0 := by
    by_contra! h
    have nn := Finset.sum_nonneg (s := Finset.univ) (fun b _ => h b)
    rw [total] at nn
    exact (not_le_of_gt neg) nn
  refine ⟨b, ?_, flip_common old new b, fun c d => flip_one_new old new b⟩
  apply sub_neg.mp
  rw [← Finset.sum_sub_distrib]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : blockOf old new c = b <;> simp [d, hc]

end WastlundMatchingExchange

end

/- Source module: GhostLocality -/
noncomputable section

open scoped BigOperators

namespace WastlundGhostLocality

variable {I R C : Type*} [Fintype I] {known : Set R}
variable {weight : R → C → ℝ} {pick : C → R}

/-- The known weights, and one cheapest unseen weight for each column. -/
noncomputable def reduced (weight : R → C → ℝ) (known : Set R) (pick : C → R)
    (r : R) (c : C) : ℝ := by
  classical
  exact if r ∈ known then weight r c else weight (pick c) c

theorem reduced_le (hmin : ∀ c r, r ∉ known → weight (pick c) c ≤ weight r c)
    (r : R) (c : C) : reduced weight known pick r c ≤ weight r c := by
  classical
  by_cases hr : r ∈ known
  · simp [reduced, hr]
  · simpa [reduced, hr] using hmin c r hr

/-- For a fixed matching with at most one unseen row, its reduced cost can be
realized exactly, without revealing the identities of further unobserved edges. -/
theorem realizeSingle (hsel : ∀ c, pick c ∉ known)
    (r : I ↪ R) (c : I ↪ C) (j : I)
    (h : ∀ a, a ≠ j → r a ∈ known) :
    ∃ r' : I ↪ R, (∀ a, a ≠ j → r' a = r a) ∧
      ∑ a, weight (r' a) (c a) = ∑ a, reduced weight known pick (r a) (c a) := by
  classical
  by_cases hj : r j ∈ known
  · refine ⟨r, fun _ _ => rfl, Finset.sum_congr rfl ?_⟩
    intro a _
    have ha : r a ∈ known := by
      by_cases e : a = j
      · simpa [e] using hj
      · exact h a e
    simp [reduced, ha]
  · let v : I → R := fun a => if a = j then pick (c j) else r a
    have hv : Function.Injective v := by
      intro a b hab
      by_cases ha : a = j <;> by_cases hb : b = j
      · exact ha.trans hb.symm
      · exfalso
        have he : pick (c j) = r b := by simpa [v, ha, hb] using hab
        apply hsel (c j)
        rw [he]
        exact h b hb
      · exfalso
        have he : r a = pick (c j) := by simpa [v, ha, hb] using hab
        apply hsel (c j)
        rw [← he]
        exact h a ha
      · apply r.injective
        simpa [v, ha, hb] using hab
    let r' : I ↪ R := ⟨v, hv⟩
    refine ⟨r', ?_, Finset.sum_congr rfl ?_⟩
    · intro a ha
      simp [r', v, ha]
    · intro a _
      by_cases e : a = j
      · subst a
        simp [r', v, reduced, hj]
      · simp [r', v, reduced, e, h a e]

/-- Locality turns optimality of a fixed cost into a test involving only known
row costs and the value of the cheapest unseen edge in each column. -/
theorem optimalityCertificate (hsel : ∀ c, pick c ∉ known)
    (hmin : ∀ c r, r ∉ known → weight (pick c) c ≤ weight r c) (value : ℝ)
    (locality : (∃ (r : I ↪ R) (c : I ↪ C), ∑ a, weight (r a) (c a) < value) →
      ∃ (r : I ↪ R) (c : I ↪ C) (j : I),
        (∀ a, a ≠ j → r a ∈ known) ∧ ∑ a, weight (r a) (c a) < value) :
    (∀ (r : I ↪ R) (c : I ↪ C), value ≤ ∑ a, weight (r a) (c a)) ↔
      ∀ (r : I ↪ R) (c : I ↪ C) (j : I), (∀ a, a ≠ j → r a ∈ known) →
        value ≤ ∑ a, reduced weight known pick (r a) (c a) := by
  classical
  constructor
  · intro h r c j hs
    obtain ⟨r', _, hcost⟩ := realizeSingle (weight := weight) hsel r c j hs
    rw [← hcost]
    exact h r' c
  · intro h r c
    by_contra! hc
    obtain ⟨r', c', j, hs, hlt⟩ := locality ⟨r, c, hc⟩
    have hsum : ∑ a, reduced weight known pick (r' a) (c' a) ≤
        ∑ a, weight (r' a) (c' a) :=
      Finset.sum_le_sum fun a _ => reduced_le hmin _ _
    exact (not_lt_of_ge ((h r' c' j hs).trans hsum)) hlt

end WastlundGhostLocality

end

/- Source module: MatchingPadding -/
noncomputable section

open Set
open scoped BigOperators
open WastlundMatchingExchange

namespace WastlundMatchingPadding

variable {K C R D : Type*}

/-- Columns outside a partial matching, to be labeled by the dummy rows. -/
abbrev Unused (c : K ↪ C) := {x : C // x ∉ range c}

def tags [Fintype C] [Fintype K] (a b : K ↪ C) : Unused a ≃ Unused b := by
  classical
  apply Fintype.equivOfCardEq
  change Fintype.card (↥(range a)ᶜ) = Fintype.card (↥(range b)ᶜ)
  rw [Fintype.card_compl_set, Fintype.card_compl_set, Fintype.card_range, Fintype.card_range]

/-- Add one distinct dummy row at each unoccupied column of a partial matching. -/
def pad (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) : C ↪ R ⊕ D := by
  classical
  let e : Set.range c ≃ K := (Equiv.ofInjective c c.injective).symm
  let first : Set.range c ↪ R := e.toEmbedding.trans r
  let leftRight : (Set.range c ⊕ Unused c) ↪ (R ⊕ D) :=
    first.sumMap labels.toEmbedding
  exact (Equiv.Set.sumCompl (Set.range c)).symm.toEmbedding.trans leftRight

theorem pad_used (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) (j : K) :
    pad r c labels (c j) = Sum.inl (r j) := by
  classical
  have hc : c j ∈ Set.range c := ⟨j,rfl⟩
  change Sum.map _ _ ((Equiv.Set.sumCompl (Set.range c)).symm (c j)) = _
  rw [Equiv.Set.sumCompl_symm_apply_of_mem hc]
  change Sum.inl (r ((Equiv.ofInjective c c.injective).symm ⟨c j,hc⟩)) = _
  have he : (Equiv.ofInjective c c.injective).symm ⟨c j,hc⟩ = j :=
    (Equiv.ofInjective c c.injective).symm_apply_apply j
  rw [he]

theorem pad_unused (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) (x : Unused c) :
    pad r c labels x = Sum.inr (labels x) := by
  classical
  change Sum.map _ _ ((Equiv.Set.sumCompl (Set.range c)).symm x.val) = _
  rw [Equiv.Set.sumCompl_symm_apply_of_notMem x.property]
  rfl

theorem pad_dummies (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) (d : D) :
    Sum.inr d ∈ Set.range (pad r c labels) := by
  refine ⟨(labels.symm d).val, ?_⟩
  simpa using pad_unused r c labels (labels.symm d)

theorem pad_cost [Fintype C] [Fintype K] (r : K ↪ R) (c : K ↪ C)
    (labels : Unused c ≃ D) (w : R → C → ℝ) :
    ∑ x, Sum.elim (fun y => w y x) (fun _ => (0:ℝ)) (pad r c labels x) =
      ∑ i, w (r i) (c i) := by
  classical
  have h (x : C) : Sum.elim (fun y => w y x) (fun _ => (0:ℝ)) (pad r c labels x) =
      ∑ i, if c i = x then w (r i) (c i) else 0 := by
    by_cases hx : x ∈ range c
    · obtain ⟨j,rfl⟩ := hx
      rw [pad_used]
      simp [c.injective.eq_iff]
    · rw [show pad r c labels x = Sum.inr (labels ⟨x,hx⟩) from pad_unused r c labels ⟨x,hx⟩]
      have hh (i : K) : c i ≠ x := fun e => hx ⟨i,e⟩
      simp [hh]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

abbrev Active (z : C ↪ R ⊕ D) := {c : C // ∃ r, z c = Sum.inl r}

def activeRows (z : C ↪ R ⊕ D) : Active z ↪ R :=
  ⟨fun x => x.property.choose, by
    intro x y h
    exact Subtype.ext (z.injective (x.property.choose_spec.trans
      ((congrArg Sum.inl h).trans y.property.choose_spec.symm)))⟩

theorem decodeEquiv (z : C ↪ R ⊕ D) (all : ∀ d : D, Sum.inr d ∈ range z) :
    Nonempty (Active z ⊕ D ≃ C) := by
  classical
  let f : Active z ⊕ D → C := Sum.elim Subtype.val (fun d => (all d).choose)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro p q h
    rcases p with x | d <;> rcases q with y | e
    · exact congrArg Sum.inl (Subtype.ext h)
    · change x.val = (all e).choose at h
      have hv := x.property.choose_spec.symm.trans ((congrArg z h).trans (all e).choose_spec)
      cases hv
    · change (all d).choose = y.val at h
      have hv := y.property.choose_spec.symm.trans ((congrArg z h.symm).trans (all d).choose_spec)
      cases hv
    · change (all d).choose = (all e).choose at h
      have hv := (all d).choose_spec.symm.trans ((congrArg z h).trans (all e).choose_spec)
      exact congrArg Sum.inr (Sum.inr.inj hv)
  · intro c
    cases h : z c with
    | inl r => exact ⟨Sum.inl ⟨c, ⟨r,h⟩⟩, rfl⟩
    | inr d => exact ⟨Sum.inr d, z.injective ((all d).choose_spec.trans h.symm)⟩

theorem activeCard [Fintype C] [Fintype D] (z : C ↪ R ⊕ D) [Fintype (Active z)]
    (all : ∀ d : D, Sum.inr d ∈ range z) :
    Fintype.card (Active z) + Fintype.card D = Fintype.card C := by
  classical
  obtain ⟨e⟩ := decodeEquiv z all
  simpa using Fintype.card_congr e

theorem activeCost [Fintype C] (z : C ↪ R ⊕ D) [Fintype (Active z)] (w : R → C → ℝ) :
    (∑ c, Sum.elim (fun r => w r c) (fun _ => (0:ℝ)) (z c)) =
      ∑ c : Active z, w (activeRows z c) c := by
  classical
  let source : C → ℝ := fun c => Sum.elim (fun r => w r c) (fun _ => (0:ℝ)) (z c)
  have ht (c : C) : source c = ∑ i : Active z, if i.val=c then w (activeRows z i) i else 0 := by
    cases h : z c with
    | inl r =>
      let j : Active z := ⟨c, ⟨r,h⟩⟩
      have hrow : activeRows z j = r := Sum.inl.inj (j.property.choose_spec.symm.trans h)
      have he (i : Active z) : i.val=c ↔ i=j := ⟨fun hi => Subtype.ext hi, fun hi => congrArg Subtype.val hi⟩
      simp_rw [he]
      simp [source, h, hrow, j]
    | inr d =>
      have he (i : Active z) : i.val ≠ c := by
        intro hi
        have hv := i.property.choose_spec.symm.trans ((congrArg z hi).trans h)
        cases hv
      simp [source, h, he]
  change (∑ c, source c) = _
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp

/-- In complete-board coordinates the switch is feasible for fixed-size partial
matchings because every padding row, used by both inputs, is retained. -/
theorem paddedExchange [Fintype C] (p q : C ↪ R ⊕ D) (w : C → R ⊕ D → ℝ)
    (hp : ∀ d : D, Sum.inr d ∈ range p) (hq : ∀ d : D, Sum.inr d ∈ range q)
    (h : ∑ c, w c (q c) < ∑ c, w c (p c)) :
    ∃ z : C ↪ R ⊕ D, (∑ c, w c (z c)) < ∑ c, w c (p c) ∧
      (∀ d : D, Sum.inr d ∈ range z) ∧
      ∀ a b, z a ∉ range p → z b ∉ range p → a=b := by
  obtain ⟨b, hc, shared, single⟩ := improvingExchange p q w h
  exact ⟨WastlundMatchingExchange.flip p q b, hc, fun d => shared ⟨hp d,hq d⟩, single⟩

theorem pad_real (r : K ↪ R) (c : K ↪ C) (labels : Unused c ≃ D) (y : R) :
    Sum.inl y ∈ range (pad r c labels) ↔ y ∈ range r := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    by_cases h : x ∈ range c
    · obtain ⟨j,rfl⟩ := h
      rw [pad_used] at hx
      exact ⟨j, Sum.inl.inj hx⟩
    · have hy := (pad_unused r c labels ⟨x,h⟩).symm.trans hx
      cases hy
  · rintro ⟨j,rfl⟩
    exact ⟨c j, pad_used r c labels j⟩

/-- At the original row/column-embedding interface, any strict improvement
implies an actual strict improvement introducing at most one unseen row. -/
theorem partialExchange [Fintype C] [Fintype K] (r₀ r₁ : K ↪ R) (c₀ c₁ : K ↪ C)
    (w : R → C → ℝ) (h : ∑ j, w (r₁ j) (c₁ j) < ∑ j, w (r₀ j) (c₀ j)) :
    ∃ (r : K ↪ R) (c : K ↪ C), (∑ j, w (r j) (c j)) < ∑ j, w (r₀ j) (c₀ j) ∧
      ∀ a b, r a ∉ range r₀ → r b ∉ range r₀ → a=b := by
  classical
  let D := Unused c₀
  let L₀ : Unused c₀ ≃ D := Equiv.refl _
  let L₁ : Unused c₁ ≃ D := tags c₁ c₀
  let p := pad r₀ c₀ L₀
  let q := pad r₁ c₁ L₁
  let W : C → R ⊕ D → ℝ := fun x => Sum.elim (fun y => w y x) (fun _ => 0)
  have hp : (∑ x, W x (p x)) = ∑ j, w (r₀ j) (c₀ j) := pad_cost _ _ _ _
  have hq : (∑ x, W x (q x)) = ∑ j, w (r₁ j) (c₁ j) := pad_cost _ _ _ _
  obtain ⟨z,hz,all,single⟩ := paddedExchange p q W
    (pad_dummies _ _ _) (pad_dummies _ _ _) (hq.trans_lt (h.trans_eq hp.symm))
  have hD : Fintype.card D = Fintype.card C - Fintype.card K := by
    change Fintype.card (↥(range c₀)ᶜ) = _
    rw [Fintype.card_compl_set, Fintype.card_range]
  have hcard := activeCard z all
  have hle := Fintype.card_le_of_injective _ c₀.injective
  have he : Fintype.card K = Fintype.card (Active z) := by omega
  let e := Fintype.equivOfCardEq he
  let rows : K ↪ R := e.toEmbedding.trans (activeRows z)
  let cols : K ↪ C := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hev : (∑ j, w (rows j) (cols j)) = ∑ x : Active z, w (activeRows z x) x :=
    Equiv.sum_comp e (fun x : Active z => w (activeRows z x) x)
  have hzc : (∑ x, W x (z x)) = ∑ x : Active z, w (activeRows z x) x :=
    activeCost z w
  refine ⟨rows, cols, hev.trans_lt (hzc.symm.trans_lt (hz.trans_eq hp)), ?_⟩
  intro a b ha hb
  have miss (j : K) (hm : rows j ∉ range r₀) : z (cols j) ∉ range p := by
    have hv : z (cols j) = Sum.inl (rows j) := (e j).property.choose_spec
    rw [hv]
    exact fun h' => hm ((pad_real r₀ c₀ L₀ _).mp h')
  exact cols.injective (single _ _ (miss a ha) (miss b hb))

theorem knownRowsOptimality [Fintype C] [Fintype K] [Nonempty K]
    (r₀ : K ↪ R) (c₀ : K ↪ C) (w : R → C → ℝ) (pick : C → R)
    (hout : ∀ x, pick x ∉ range r₀) (hmin : ∀ x y, y ∉ range r₀ → w (pick x) x ≤ w y x) :
    (∀ (r : K ↪ R) (c : K ↪ C), (∑ j, w (r₀ j) (c₀ j)) ≤ ∑ j, w (r j) (c j)) ↔
      ∀ (r : K ↪ R) (c : K ↪ C) (j : K), (∀ a, a ≠ j → r a ∈ range r₀) →
        (∑ i, w (r₀ i) (c₀ i)) ≤ ∑ i, WastlundGhostLocality.reduced w (range r₀) pick (r i) (c i) := by
  classical
  apply WastlundGhostLocality.optimalityCertificate hout hmin
  rintro ⟨r₁,c₁,h⟩
  obtain ⟨r,c,hl,hs⟩ := partialExchange r₀ r₁ c₀ c₁ w h
  by_cases hu : ∃ a, r a ∉ range r₀
  · obtain ⟨a,ha⟩ := hu
    refine ⟨r,c,a,?_,hl⟩
    intro j hj
    by_contra hj'
    exact hj (hs j a hj' ha)
  · exact ⟨r,c,Classical.choice inferInstance,fun a _ => by
      by_contra ha
      exact hu ⟨a,ha⟩,hl⟩

end WastlundMatchingPadding

end

/- Source module: MatchingNesting -/
noncomputable section

open Set
open scoped BigOperators
open WastlundMatchingExchange

namespace WastlundMatchingNesting

variable {I R : Type*}

def other (old new : I ↪ R) (b : Block old new) : I ↪ R := by
  classical
  refine ⟨fun c => if blockOf old new c = b then old c else new c, ?_⟩
  intro x y he
  by_cases hx : blockOf old new x = b <;> by_cases hy : blockOf old new y = b
  · exact old.injective (by simpa [hx,hy] using he)
  · have hm : old x = new y := by simpa [hx,hy] using he
    exact (hy ((shared_block old new hm).trans hx)).elim
  · have hm : new x = old y := by simpa [hx,hy] using he
    exact (hx ((shared_block old new hm.symm).trans hy)).elim
  · exact new.injective (by simpa [hx,hy] using he)

@[simp] theorem other_on (old new : I ↪ R) (b : Block old new) (c : I)
    (h : blockOf old new c = b) : other old new b c = old c := by
  classical
  change (if blockOf old new c = b then old c else new c) = old c
  exact if_pos h

@[simp] theorem other_off (old new : I ↪ R) (b : Block old new) (c : I)
    (h : blockOf old new c ≠ b) : other old new b c = new c := by
  classical
  change (if blockOf old new c = b then old c else new c) = new c
  exact if_neg h

theorem other_common (old new : I ↪ R) (b : Block old new) :
    range old ∩ range new ⊆ range (other old new b) := by
  classical
  rintro _ ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩
  have hcd := shared_block old new hd.symm
  by_cases hc : blockOf old new c = b
  · exact ⟨c, by simp [ hc]⟩
  · have hd' : blockOf old new d ≠ b := fun h => hc (hcd.symm.trans h)
    exact ⟨d, by simpa [ hd'] using hd⟩

theorem conserve [Fintype I] (old new : I ↪ R) (b : Block old new) (w : I → R → ℝ) :
    ∑ c, w c (WastlundMatchingExchange.flip old new b c) + ∑ c, w c (other old new b c) =
      ∑ c, w c (old c) + ∑ c, w c (new c) := by
  classical
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : blockOf old new c = b <;> simp [h, add_comm]

theorem one_lost [Fintype I] (old new : I ↪ R) (b : Block old new) {a c : I}
    (ha : old a ∉ range (WastlundMatchingExchange.flip old new b)) (hc : old c ∉ range (WastlundMatchingExchange.flip old new b)) : a = c := by
  classical
  let A := Finset.univ.map old
  let B := Finset.univ.map (WastlundMatchingExchange.flip old new b)
  have hA (y : R) : y ∈ A ↔ y ∈ range old := by simp [A, Set.mem_range]
  have hB (y : R) : y ∈ B ↔ y ∈ range (WastlundMatchingExchange.flip old new b) := by simp [B, Set.mem_range]
  have hcard : A.card = B.card := by simp [A, B]
  have hgain : (B \ A).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨x', rfl⟩ := (hB x).mp (Finset.mem_sdiff.mp hx).1
    obtain ⟨y', rfl⟩ := (hB y).mp (Finset.mem_sdiff.mp hy).1
    have e := flip_one_new old new b
      (fun h => (Finset.mem_sdiff.mp hx).2 ((hA _).mpr h))
      (fun h => (Finset.mem_sdiff.mp hy).2 ((hA _).mpr h))
    exact congrArg (WastlundMatchingExchange.flip old new b) e
  have hloss : (A \ B).card ≤ 1 := (Finset.card_sdiff_comm hcard).le.trans hgain
  have hmem (x : I) (h : old x ∉ range (WastlundMatchingExchange.flip old new b)) : old x ∈ A \ B :=
    Finset.mem_sdiff.mpr ⟨(hA _).mpr ⟨x,rfl⟩, fun h' => h ((hB _).mp h')⟩
  exact old.injective (Finset.card_le_one.mp hloss _ (hmem a ha) _ (hmem c hc))

theorem dropped (old new : I ↪ R) {a : I} (h : old a ∉ range new) :
    old a ∉ range (WastlundMatchingExchange.flip old new (blockOf old new a)) := by
  classical
  rintro ⟨c, hc⟩
  by_cases e : blockOf old new c = blockOf old new a
  · exact h ⟨c, by simpa [e] using hc⟩
  · have q : c = a := old.injective (by simpa [e] using hc)
    exact e (congrArg (blockOf old new) q)

/-- Dummy-completed assignment nesting. The old allocation uses the private
dummy at the forbidden column. The new allocation omits that dummy. A common
collection of mandatory rows encodes the remaining padding rows. -/
theorem nested [Fintype I] (old new : I ↪ R) (w : I → R → ℝ) (mandatory : Set R)
    (x0 : I) (privateRow : R) (h0 : old x0 = privateRow) (hn : privateRow ∉ range new)
    (hm : mandatory ⊆ range old ∩ range new)
    (oldOpt : ∀ a : I ↪ R, mandatory ⊆ range a → a x0 = privateRow →
      (∑ c, w c (a c)) ≤ ∑ c, w c (old c) → range old ⊆ range a)
    (newOpt : ∀ a : I ↪ R, mandatory ⊆ range a → privateRow ∉ range a →
      (∑ c, w c (new c)) ≤ ∑ c, w c (a c)) :
    range old ⊆ insert privateRow (range new) := by
  classical
  rintro _ ⟨x,rfl⟩
  by_cases hx : old x ∈ range new
  · exact Or.inr hx
  by_cases hb : blockOf old new x = blockOf old new x0
  · have hd0 : old x0 ∉ range new := by rwa [h0]
    have hd' : old x ∉ range (WastlundMatchingExchange.flip old new (blockOf old new x0)) := by
      rw [← hb]
      exact dropped old new hx
    have he := one_lost old new _ hd' (dropped old new hd0)
    exact Or.inl ((congrArg old he).trans h0)
  · let b := blockOf old new x
    have hb0 : blockOf old new x0 ≠ b := Ne.symm hb
    have ho : WastlundMatchingExchange.flip old new b x0 = privateRow := by simpa [hb0] using h0
    have hno : privateRow ∉ range (other old new b) := by
      rintro ⟨z,hz⟩
      by_cases e : blockOf old new z = b
      · have hzx : z = x0 := old.injective ((by simpa [e] using hz : old z = privateRow).trans h0.symm)
        exact hb0 (hzx ▸ e)
      · exact hn ⟨z, by simpa [e] using hz⟩
    have nc := newOpt (other old new b) (hm.trans (other_common old new b)) hno
    have cs := conserve old new b w
    have oc : (∑ c, w c (WastlundMatchingExchange.flip old new b c)) ≤ ∑ c, w c (old c) := by linarith
    have oi := oldOpt (WastlundMatchingExchange.flip old new b) (hm.trans (flip_common old new b)) ho oc
    exact (dropped old new hx (oi ⟨x,rfl⟩)).elim

end WastlundMatchingNesting

end

/- Source module: PartialNesting -/
noncomputable section
open Set
open scoped BigOperators
open WastlundMatchingPadding

namespace WastlundPartialNesting

variable {K R C D : Type*}

theorem decodePartial [Fintype K] [Fintype C] [Fintype D] (z : C ↪ R ⊕ D)
    (all : ∀ d, Sum.inr d ∈ range z) (hcard : Fintype.card K + Fintype.card D = Fintype.card C)
    (w : R → C → ℝ) :
    ∃ (r : K ↪ R) (c : K ↪ C),
      ((∑ x, Sum.elim (fun y => w y x) (fun _ => (0:ℝ)) (z x)) = ∑ i, w (r i) (c i)) ∧
      ∀ x y, z x = Sum.inl y ↔ ∃ i, c i = x ∧ r i = y := by
  classical
  have hc := activeCard z all
  let e := Fintype.equivOfCardEq (show Fintype.card K = Fintype.card (Active z) by omega)
  let r := e.toEmbedding.trans (activeRows z)
  let c := e.toEmbedding.trans (⟨Subtype.val,Subtype.val_injective⟩ : Active z ↪ C)
  refine ⟨r,c,(activeCost z w).trans (Equiv.sum_comp e (fun x : Active z => w (activeRows z x) x)).symm,?_⟩
  intro x y
  constructor
  · intro h
    let q : Active z := ⟨x,⟨y,h⟩⟩
    obtain ⟨i,hi⟩ := e.surjective q
    refine ⟨i,congrArg Subtype.val hi,?_⟩
    change activeRows z (e i) = y
    rw [hi]
    exact Sum.inl.inj (q.property.choose_spec.symm.trans h)
  · rintro ⟨i,rfl,rfl⟩
    exact (e i).property.choose_spec

/-- A private row at the forbidden column makes the smaller matching and
the enlarged matching partial embeddings with the same number of slots. -/
theorem partialNested [Fintype K] [Fintype C]
    (r₀ r₁ : K ↪ R) (c₀ c₁ : K ↪ C) (j₀ : K) (w : R → C → ℝ)
    (hn : r₀ j₀ ∉ range r₁)
    (oldOpt : ∀ (r : K ↪ R) (c : K ↪ C),
      (∃ i, c i = c₀ j₀ ∧ r i = r₀ j₀) →
      (∑ i, w (r i) (c i)) ≤ ∑ i, w (r₀ i) (c₀ i) → range r₀ ⊆ range r)
    (newOpt : ∀ (r : K ↪ R) (c : K ↪ C), r₀ j₀ ∉ range r →
      (∑ i, w (r₁ i) (c₁ i)) ≤ ∑ i, w (r i) (c i)) :
    range r₀ ⊆ insert (r₀ j₀) (range r₁) := by
  classical
  let D := Unused c₀
  let L₀ : Unused c₀ ≃ D := Equiv.refl _
  let L₁ : Unused c₁ ≃ D := tags c₁ c₀
  let p := pad r₀ c₀ L₀
  let q := pad r₁ c₁ L₁
  let W : C → R ⊕ D → ℝ := fun x => Sum.elim (fun y => w y x) (fun _ => 0)
  let M : Set (R ⊕ D) := range Sum.inr
  have hc : Fintype.card K + Fintype.card D = Fintype.card C := by
    change Fintype.card K + Fintype.card (↥(range c₀)ᶜ) = _
    rw [Fintype.card_compl_set,Fintype.card_range]
    have h := Fintype.card_le_of_injective _ c₀.injective
    omega
  have hp : (∑ x, W x (p x)) = ∑ i, w (r₀ i) (c₀ i) := pad_cost _ _ _ _
  have hq : (∑ x, W x (q x)) = ∑ i, w (r₁ i) (c₁ i) := pad_cost _ _ _ _
  have mand : M ⊆ range p ∩ range q := by
    rintro _ ⟨d,rfl⟩
    exact ⟨pad_dummies _ _ _ d,pad_dummies _ _ _ d⟩
  have npriv : Sum.inl (r₀ j₀) ∉ range q := fun h => hn ((pad_real r₁ c₁ L₁ _).mp h)
  have H := WastlundMatchingNesting.nested p q W M (c₀ j₀) (Sum.inl (r₀ j₀))
    (pad_used _ _ _ j₀) npriv mand
  have P : range p ⊆ insert (Sum.inl (r₀ j₀)) (range q) := by
    apply H
    · intro z hz he hle
      obtain ⟨r,c,hcost,edges⟩ := decodePartial z (fun d => hz ⟨d,rfl⟩) hc w
      have rs := oldOpt r c ((edges _ _).mp he) (hcost.symm.trans_le (hle.trans_eq hp))
      rintro y hy
      cases y with
      | inr d => exact hz ⟨d,rfl⟩
      | inl y =>
        obtain ⟨i,hi⟩ := rs ((pad_real r₀ c₀ L₀ y).mp hy)
        exact ⟨c i,(edges _ _).mpr ⟨i,rfl,hi⟩⟩
    · intro z hz hno
      obtain ⟨r,c,hcost,edges⟩ := decodePartial z (fun d => hz ⟨d,rfl⟩) hc w
      have no : r₀ j₀ ∉ range r := by
        rintro ⟨i,hi⟩
        exact hno ⟨c i,(edges _ _).mpr ⟨i,rfl,hi⟩⟩
      exact hq.trans_le ((newOpt r c no).trans_eq hcost.symm)
  intro y hy
  obtain h | h := P ((pad_real r₀ c₀ L₀ y).mpr hy)
  · exact Or.inl (Sum.inl.inj h)
  · exact Or.inr ((pad_real r₁ c₁ L₁ y).mp h)

end WastlundPartialNesting

end

/- Source module: GhostCloneCost -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostCloneCost

open WastlundGhostPhysical WastlundGhostDeletion

variable {R C K : Type*} [DecidableEq R] [DecidableEq C] [Fintype K]

def allowed (S : Set C) (r : R ⊕ C) (c : C) : Prop :=
  ∀ j, r = Sum.inr j → j=c ∧ j∈S

def cost (w : R → C → ℝ) (x : C → ℝ) (S : Set C) (B : ℝ) (r : R ⊕ C) (c : C) : ℝ := by
  classical
  exact if allowed S r c then (physical r c).1.elim (x c) (fun y => w y c) else B+1

theorem physicalScore (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (h : ∀ i, allowed S (r i) (c i)) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) :
    (∑ i, cost w x S B (r i) (c i)) = amount w x (edges r c) := by
  classical
  rw [price]
  exact Finset.sum_congr rfl (fun i _ => by simp [cost,h i])

theorem penaltyExceeds (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ r c, 0 ≤ w r c)
    (hx : ∀ c, 0 ≤ x c) (bad : ¬ ∀ i, allowed S (r i) (c i)) :
    B < ∑ i, cost w x S B (r i) (c i) := by
  classical
  push_neg at bad
  obtain ⟨i,hi⟩ := bad
  have nonneg (j : K) : 0 ≤ cost w x S B (r j) (c j) := by
    unfold cost
    split
    · cases hr : r j with
      | inl a => simpa [physical,hr] using hw a (c j)
      | inr d => simpa [physical,hr] using hx (c j)
    · linarith
  have he := Finset.single_le_sum (f := fun j : K => cost w x S B (r j) (c j))
    (fun j _ => nonneg j) (Finset.mem_univ i)
  have hc : cost w x S B (r i) (c i) = B+1 := by simp [cost,hi]
  rw [hc] at he
  linarith

theorem respectsEnabled (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (h : ∀ i, allowed S (r i) (c i)) :
    respects r c ∧ enabled S (edges r c) := by
  classical
  refine ⟨fun i j e => (h i j e).1,?_⟩
  intro j hj
  obtain ⟨i,_,he⟩ := Finset.mem_map.mp hj
  have hcol : c i = j := congrArg Prod.snd he
  cases hr : r i with
  | inl a =>
    have hrow := congrArg Prod.fst he
    simp [physical,hr] at hrow
  | inr d =>
    have h := h i d hr
    exact (h.1.trans hcol) ▸ h.2

/-- A sufficiently cheap minimizer of the unrestricted cloned board is
physical, legal, and enabled. Its cloned cost is its original edge cost. -/
theorem decodeBelow (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ r c, 0 ≤ w r c)
    (hx : ∀ c, 0 ≤ x c) (hle : (∑ i, cost w x S B (r i) (c i)) ≤ B) :
    WastlundGhostEdge.Legal (edges r c) ∧ enabled S (edges r c) ∧
      (∑ i, cost w x S B (r i) (c i)) = amount w x (edges r c) := by
  have ha : ∀ i, allowed S (r i) (c i) := by
    by_contra hn
    exact (not_lt_of_ge hle) (penaltyExceeds S r c w x B hB hw hx hn)
  have he := respectsEnabled S r c ha
  exact ⟨edges_legal r c he.1,he.2,physicalScore S r c ha w x B⟩

end WastlundGhostCloneCost

end

/- Source module: GhostPrivateRow -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostPrivateRow

variable {K R C : Type*}

def extendRows (r : K ↪ R) : Option K ↪ Option R where
  toFun := Option.map r
  inj' := by
    rintro (_|i) (_|j) h <;> simp_all

def extendCols (c : K ↪ C) (b : C) (hb : ∀ i, c i ≠ b) : Option K ↪ C where
  toFun := fun i => i.elim b c
  inj' := by
    rintro (_|i) (_|j) h
    · rfl
    · exact (hb _ h.symm).elim
    · exact (hb _ h).elim
    · exact congrArg some (c.injective h)

private theorem isSomeAt (r : K ↪ Option R) (j : K) (hj : r j = none)
    (i : {i : K // i ≠ j}) : ∃ y, r i.val = some y := by
  cases e : r i.val with
  | some y => exact ⟨y,rfl⟩
  | none => exact (i.property (r.injective (e.trans hj.symm))).elim

def removeRows (r : K ↪ Option R) (j : K) (hj : r j = none) :
    {i : K // i ≠ j} ↪ R where
  toFun := fun i => (isSomeAt r j hj i).choose
  inj' := by
    intro a b h
    exact Subtype.ext (r.injective ((isSomeAt r j hj a).choose_spec.trans
      ((congrArg some h).trans (isSomeAt r j hj b).choose_spec.symm)))

theorem fillRemoved (r : K ↪ Option R) (j : K) (hj : r j = none) (i : {i : K // i ≠ j}) :
    r i.val = some (removeRows r j hj i) := (isSomeAt r j hj i).choose_spec

def removeCols (c : K ↪ C) (j : K) : {i : K // i≠j} ↪ C :=
  (⟨Subtype.val,Subtype.val_injective⟩ : {i : K // i≠j} ↪ K).trans c

theorem avoidsRemoved (c : K ↪ C) (j : K) (i : {i : K // i≠j}) :
    removeCols c j i ≠ c j := fun h => i.property (c.injective h)

theorem extendScore [Fintype K] (r : K ↪ R) (c : K ↪ C) (b : C) (hb : ∀ i, c i ≠ b)
    (w : R → C → ℝ) :
    (∑ i, (extendRows r i).elim 0 (fun a => w a (extendCols c b hb i))) =
      ∑ i, w (r i) (c i) := by
  rw [Fintype.sum_option]
  change 0 + (∑ i, w (r i) (c i)) = _
  exact zero_add _

theorem removeScore [Fintype K] [DecidableEq K] (r : K ↪ Option R) (c : K ↪ C) (j : K)
    (hj : r j=none) (w : R → C → ℝ) :
    (∑ i, (r i).elim 0 (fun a => w a (c i))) =
      ∑ i : {i : K // i≠j}, w (removeRows r j hj i) (removeCols c j i) := by
  classical
  let f (i : K) := (r i).elim 0 (fun a => w a (c i))
  let E : Option {i : K // i ≠ j} ≃ K :=
    { toFun := fun i => i.elim j Subtype.val
      invFun := fun i => if h : i=j then none else some ⟨i,h⟩
      left_inv := by
        rintro (_|i)
        · simp
        · simp [i.property]
      right_inv := by
        intro i
        by_cases h : i=j <;> simp [h] }
  have ht := Equiv.sum_comp E f
  rw [Fintype.sum_option] at ht
  have hzero : f (E none) = 0 := by change (r j).elim 0 _ = 0; rw [hj]; rfl
  rw [hzero,zero_add] at ht
  calc
    _ = ∑ i : {i : K // i≠j}, f i := ht.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change (r i.val).elim 0 (fun a => w a (c i.val)) = w _ (c i.val)
      rw [fillRemoved r j hj i]; rfl

theorem oldRows (r : K ↪ R) :
    Set.range (extendRows r) = insert none (some '' Set.range r) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | none => exact Or.inl rfl
    | some j => exact Or.inr ⟨r j,⟨j,rfl⟩,rfl⟩
  · rintro (rfl | ⟨_,⟨i,rfl⟩,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩

end WastlundGhostPrivateRow

end

/- Source module: GhostDecodedRows -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostDecodedRows
open WastlundGhostEdge WastlundGhostDeletion WastlundGhostPhysical WastlundGhostCloneCost
open WastlundGhostSwitch WastlundGhostStatistic

variable {R C K : Type*} [DecidableEq R] [DecidableEq C] [Fintype K]

theorem allowedRows (s : Finset (Option R × C)) (hl : Legal s) (S : Set C) (hs : enabled S s) :
    ∀ j, allowed S (rows s hl j) (cols s hl j) := by
  rintro ⟨⟨o,c⟩,hc⟩ b he
  cases o with
  | none =>
    have h : c=b := Sum.inr.inj he
    exact ⟨h.symm,h ▸ hs c hc⟩
  | some r => cases he

theorem scoreRows (s : Finset (Option R × C)) (hl : Legal s) (S : Set C) (hs : enabled S s)
    (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) :
    (∑ j, cost w x S B (rows s hl j) (cols s hl j)) = amount w x s := by
  rw [physicalScore S _ _ (allowedRows s hl S hs),roundtrip]

theorem idEmbed (r : K ↪ R ⊕ C) (c : K ↪ C) (hr : respects r c) (i : K) :
    rowId (physical (r i) (c i)) = r i := by
  cases e : r i with
  | inl s => rfl
  | inr b =>
    change Sum.inr (c i) = Sum.inr b
    exact congrArg Sum.inr (hr i b e).symm

theorem rowMember (r : K ↪ R ⊕ C) (c : K ↪ C) (hr : respects r c) {a : Option R × C}
    (ha : a ∈ edges r c) : rowId a ∈ range r := by
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp ha
  exact ⟨i,(idEmbed r c hr i).symm.trans (congrArg rowId hi)⟩

theorem fullCertificate (k : ℕ) (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (hc : Fintype.card K=k) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (v : Finset (Option R × C))
    (hv : best (family k S) w x v) (hsmall : amount w x v ≤ B) :
    amount w x v ≤ ∑ j,cost w x S B (r j) (c j) := by
  classical
  by_cases hs : (∑ j,cost w x S B (r j) (c j)) ≤ B
  · obtain ⟨legal,en,hp⟩ := decodeBelow S r c w x B hB hw hx hs
    rw [hp]
    exact hv.2 _ ⟨legal,(edgesCard r c).trans hc,en⟩
  · exact hsmall.trans (lt_of_not_ge hs).le

theorem smallCertificate [Fintype R] [Fintype C]
    (k : ℕ) (S : Set C) (b : C) (r : K ↪ R ⊕ C) (c : K ↪ C) (havoid : ∀ i,c i ≠ b)
    (hc : Fintype.card K=k) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ r c,0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (p : Finset (Option R × C))
    (hp : uniqueBest (small k S b) w x p) (hcheap : amount w x p ≤ B)
    (hl : (∑ j,cost w x S B (r j) (c j)) ≤ amount w x p) :
    ∀ a ∈ p,rowId a ∈ range r := by
  classical
  have ha : ∀ i, allowed S (r i) (c i) := by
    by_contra hn
    exact (not_lt_of_ge (hl.trans hcheap)) (penaltyExceeds S r c w x B hB hw hx hn)
  have good := respectsEnabled S r c ha
  have hav : ∀ e∈edges r c,e.2 ≠ b := by
    intro e he
    obtain ⟨j,_,h⟩ := Finset.mem_map.mp he
    exact (congrArg Prod.snd h) ▸ havoid j
  have hE : edges r c ∈ small k S b :=
    ⟨⟨edges_legal r c good.1,(edgesCard r c).trans hc,good.2⟩,hav⟩
  rw [physicalScore S _ _ ha] at hl
  have hopt : best (small k S b) w x (edges r c) := ⟨hE,fun t ht => hl.trans (hp.1.2 t ht)⟩
  have he := hp.2 _ hopt
  intro a hmem
  exact rowMember r c good.1 (he ▸ hmem)

end WastlundGhostDecodedRows

end

/- Source module: GhostPhysicalNesting -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostPhysicalNesting
open WastlundGhostPrivateRow WastlundGhostDecodedRows WastlundGhostPhysical
open WastlundGhostEdge WastlundGhostCloneCost WastlundGhostDeletion WastlundGhostStatistic WastlundGhostSwitch

variable {R C K : Type*} [DecidableEq R] [DecidableEq C]

private theorem someAt (r : K ↪ Option R) (hn : none ∉ range r) (i : K) :
    ∃ a, r i = some a := by
  cases he : r i with
  | none => exact (hn ⟨i,he⟩).elim
  | some a => exact ⟨a,rfl⟩

def fromSome (r : K ↪ Option R) (hn : none ∉ range r) : K ↪ R where
  toFun := fun i => (someAt r hn i).choose
  inj' := by
    intro i j e
    exact r.injective ((someAt r hn i).choose_spec.trans
      ((congrArg some e).trans (someAt r hn j).choose_spec.symm))

theorem fromSome_eq (r : K ↪ Option R) (hn : none ∉ range r) (i : K) :
    r i = some (fromSome r hn i) := (someAt r hn i).choose_spec

/-- The unique smaller physical matching avoids b. Every augmented row it
uses, including each ghost clone, is retained by the full physical optimum. -/
theorem physicalNested [Fintype R] [Fintype C]
    (k : ℕ) (S : Set C) (b : C) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ r c, 0 ≤ w r c) (hx : ∀ c, 0 ≤ x c) (p v : Finset (Edge R C))
    (hp : uniqueBest (small k S b) w x p) (hv : best (family (k+1) S) w x v)
    (hc : amount w x v ≤ B) :
    range (rows p hp.1.1.1.1) ⊆ range (rows v hv.1.1) := by
  classical
  let A := R ⊕ C
  let J := Option (↥p)
  let old := rows p hp.1.1.1.1
  let oldC := cols p hp.1.1.1.1
  have avoid (i : p) : oldC i ≠ b := hp.1.1.2 i.val i.property
  have cardP : p.card = k := hp.1.1.1.2.1
  have cardV : v.card = k+1 := hv.1.2.1
  have cardJ : Fintype.card J = k+1 := by simp [J,cardP]
  let E : J ≃ (↥v) := Fintype.equivOfCardEq (by rw [cardJ,Fintype.card_coe,cardV])
  let new := E.toEmbedding.trans (rows v hv.1.1)
  let c₁ := E.toEmbedding.trans (cols v hv.1.1)
  let r₁ : J ↪ Option A := new.trans ⟨some,Option.some_injective _⟩
  let r₀ : J ↪ Option A := extendRows old
  let c₀ : J ↪ C := extendCols oldC b avoid
  let σ := cost w x S B
  let W (r : Option A) (c : C) := r.elim 0 (fun s => σ s c)
  have hpScore : (∑ i, W (r₀ i) (c₀ i))=amount w x p := by
    exact (extendScore old oldC b avoid σ).trans (scoreRows p _ S hp.1.1.1.2.2 w x B)
  have hvScore : (∑ i, W (r₁ i) (c₁ i))=amount w x v := by
    exact (Equiv.sum_comp E (fun j : v => σ (rows v hv.1.1 j) (cols v hv.1.1 j))).trans
      (scoreRows v _ S hv.1.2.2 w x B)
  have hpCheap := (WastlundGhostThreshold.smallerLe k S b w x hw hx p v hp.1 hv.1).trans hc
  have newNo : r₀ none ∉ range r₁ := by rintro ⟨i,hi⟩; cases hi
  have H := WastlundPartialNesting.partialNested r₀ r₁ c₀ c₁ none W newNo
  have nest : range r₀ ⊆ insert (r₀ none) (range r₁) := by
    apply H
    · intro r c hfixed hle
      obtain ⟨j,hcol,hrow⟩ := hfixed
      change c j=b at hcol
      change r j=none at hrow
      let r' := removeRows r j hrow
      let c' := removeCols c j
      have hcard : Fintype.card {i : J // i≠j}=k := by
        rw [Fintype.card_subtype_compl]
        simp [cardJ]
      have hlow : (∑ i,σ (r' i) (c' i)) ≤ amount w x p :=
        (removeScore r c j hrow σ).symm.trans_le (hle.trans_eq hpScore)
      have lab := smallCertificate k S b r' c' (fun i => hcol ▸ avoidsRemoved c j i)
        hcard w x B hB hw hx p hp hpCheap hlow
      rintro y ⟨i,rfl⟩
      cases i with
      | none => exact ⟨j,hrow⟩
      | some i =>
        obtain ⟨l,hl⟩ := lab i.val i.property
        exact ⟨l.val,(fillRemoved r j hrow l).trans (congrArg some hl)⟩
    · intro r c hnod
      change none ∉ range r at hnod
      let r' := fromSome r hnod
      have sc : (∑ i, W (r i) (c i)) = ∑ i,σ (r' i) (c i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [fromSome_eq r hnod i]
        rfl
      rw [hvScore,sc]
      exact fullCertificate (k+1) S r' c cardJ w x B hB hw hx v hv hc
  intro a ha
  obtain ⟨i,hi⟩ := ha
  have hmem : some a ∈ range r₀ := ⟨some i,congrArg some hi⟩
  rcases nest hmem with hn | ⟨j,hj⟩
  · cases hn
  · exact ⟨E j,Option.some.inj hj⟩

end WastlundGhostPhysicalNesting

end

/- Source module: ObservedMatching -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundObservedMatching

variable {K R C : Type*} [Fintype K]

/-- A candidate uses exactly one previously unknown row. That row's identity
in the template is immaterial once its column's minimum has been observed. -/
abbrev Template (K R C : Type*) (U : Set R) :=
  {t : (K ↪ R) × (K ↪ C) × K //
    t.1 t.2.2 ∉ U ∧ ∀ i, i ≠ t.2.2 → t.1 i ∈ U}

abbrev Rows {U : Set R} (s : Template K R C U) := s.val.1
abbrev Cols {U : Set R} (s : Template K R C U) := s.val.2.1
abbrev newSlot {U : Set R} (s : Template K R C U) := s.val.2.2
abbrev newCol {U : Set R} (s : Template K R C U) := Cols s (newSlot s)

abbrev Information (U : Set R) (C : Type*) := (↥U → C → ℝ) × (C → ℝ)

def reported {U : Set R} (v : Information U C) (y : R) (c : C) : ℝ := by
  classical
  exact if h : y ∈ U then v.1 ⟨y,h⟩ c else v.2 c

theorem measurableReported {U : Set R} (y : R) (c : C) :
    Measurable (fun v : Information U C => reported v y c) := by
  classical
  by_cases h : y ∈ U
  · simp only [reported, dif_pos h]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [reported, dif_neg h]
    exact (measurable_pi_apply _).comp measurable_snd

def smallTest (r₀ : K ↪ R) (c₀ : K ↪ C) (v : Information (range r₀) C) : Prop :=
  ∀ (r : K ↪ R) (c : K ↪ C) (j : K), (∀ i, i ≠ j → r i ∈ range r₀) →
    (∑ i, v.1 ⟨r₀ i, ⟨i,rfl⟩⟩ (c₀ i)) ≤ ∑ i, reported v (r i) (c i)

theorem measurableSmallTest [Fintype R] [Fintype C] (r₀ : K ↪ R) (c₀ : K ↪ C) :
    MeasurableSet {v | smallTest r₀ c₀ v} := by
  classical
  unfold smallTest
  simp_rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro r
  apply MeasurableSet.iInter
  intro c
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro _
  apply measurableSet_le
  · apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · apply Finset.measurable_sum
    intro i _
    exact measurableReported _ _

theorem smallOptimality [Fintype C] [Nonempty K] (r₀ : K ↪ R) (c₀ : K ↪ C)
    (w : R → C → ℝ) (pick : C → R)
    (ho : ∀ c, pick c ∉ range r₀) (hm : ∀ c y, y ∉ range r₀ → w (pick c) c ≤ w y c) :
    smallTest r₀ c₀ ((fun y c => w y.val c),fun c => w (pick c) c) ↔
      ∀ (r : K ↪ R) (c : K ↪ C), (∑ i, w (r₀ i) (c₀ i)) ≤ ∑ i, w (r i) (c i) := by
  classical
  have eqn (y : R) (c : C) :
      reported ((fun y : ↥(range r₀) => fun c => w y.val c),fun c => w (pick c) c) y c =
        WastlundGhostLocality.reduced w (range r₀) pick y c := by
    by_cases h : y ∈ range r₀ <;> simp [reported,WastlundGhostLocality.reduced,h]
  simpa only [smallTest, eqn] using
    (WastlundMatchingPadding.knownRowsOptimality r₀ c₀ w pick ho hm).symm

def price {U : Set R} (s : Template K R C U) (v : Information U C) : ℝ := by
  classical
  exact ∑ i, if h : Rows s i ∈ U then v.1 ⟨Rows s i,h⟩ (Cols s i) else v.2 (Cols s i)

theorem measurablePrice {U : Set R} (s : Template K R C U) : Measurable (price s) := by
  classical
  unfold price
  apply Finset.measurable_sum
  intro i _
  by_cases h : Rows s i ∈ U
  · simp only [dif_pos h]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [dif_neg h]
    exact (measurable_pi_apply _).comp measurable_snd

def fill {U : Set R} (s : Template K R C U) (pick : C → R) (ho : ∀ c, pick c ∉ U) : K ↪ R := by
  classical
  let v (i : K) := if i = newSlot s then pick (newCol s) else Rows s i
  refine ⟨v, ?_⟩
  intro i j h
  by_cases hi : i = newSlot s <;> by_cases hj : j = newSlot s
  · exact hi.trans hj.symm
  · have e : pick (newCol s) = Rows s j := by simpa [v,hi,hj] using h
    exact (ho _ (e.symm ▸ s.property.2 j hj)).elim
  · have e : Rows s i = pick (newCol s) := by simpa [v,hi,hj] using h
    exact (ho _ (e ▸ s.property.2 i hi)).elim
  · exact (Rows s).injective (by simpa [v,hi,hj] using h)

theorem fill_apply {U : Set R} (s : Template K R C U) (pick : C → R)
    (ho : ∀ c, pick c ∉ U) (i : K) [DecidableEq K] :
    fill s pick ho i = if i = newSlot s then pick (newCol s) else Rows s i := by
  classical
  have h₀ : fill s pick ho i =
      @ite R (i = newSlot s) (Classical.propDecidable _) (pick (newCol s)) (Rows s i) := rfl
  rw [h₀]
  by_cases hi : i = newSlot s <;> simp only [hi,if_true,if_false]

theorem fillPrice {U : Set R} (s : Template K R C U) (w : R → C → ℝ)
    (pick : C → R) (ho : ∀ c, pick c ∉ U) :
    (∑ i, w (fill s pick ho i) (Cols s i)) =
      price s ((fun y c => w y.val c),fun c => w (pick c) c) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = newSlot s
  · subst i
    simp [fill_apply, s.property.1]
  · simp [fill_apply, hi, s.property.2 i hi]

theorem priceLe {U : Set R} (s : Template K R C U) (w : R → C → ℝ) (pick : C → R)
    (hm : ∀ c y, y ∉ U → w (pick c) c ≤ w y c) :
    price s ((fun y c => w y.val c),fun c => w (pick c) c) ≤ ∑ i, w (Rows s i) (Cols s i) := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases h : Rows s i ∈ U
  · simp [h]
  · simpa [h] using hm (Cols s i) (Rows s i) h

/-- If an actual optimum has precisely one new row, minimizing the observable
template price produces an actual optimal matching with the chosen new column. -/
theorem realizeOptimal {U : Set R} (opt sel : Template K R C U) (w : R → C → ℝ) (pick : C → R)
    (ho : ∀ c, pick c ∉ U) (hm : ∀ c y, y ∉ U → w (pick c) c ≤ w y c)
    (hopt : ∀ (r : K ↪ R) (c : K ↪ C), (∑ i, w (Rows opt i) (Cols opt i)) ≤ ∑ i, w (r i) (c i))
    (hsel : price sel ((fun y c => w y.val c),fun c => w (pick c) c) ≤
      price opt ((fun y c => w y.val c),fun c => w (pick c) c)) :
    (∑ i, w (fill sel pick ho i) (Cols sel i)) = ∑ i, w (Rows opt i) (Cols opt i) := by
  apply le_antisymm _ (hopt _ _)
  rw [fillPrice]
  exact hsel.trans (priceLe opt w pick hm)


def support (r : K ↪ R) (c : K ↪ C) : Finset (R × C) := by
  classical
  exact Finset.univ.image fun i => (r i,c i)

theorem supportCost (r : K ↪ R) (c : K ↪ C) (w : R → C → ℝ) :
    (∑ e ∈ support r c, w e.1 e.2) = ∑ i, w (r i) (c i) := by
  classical
  exact Finset.sum_image (fun i _ j _ h => r.injective (congrArg Prod.fst h))

/-- On a board with no physical ties, the observable template's distinguished
winner is the actual new edge of every optimal enlarged matching. -/
theorem selectedEdge {U : Set R} (opt sel : Template K R C U) (w : R → C → ℝ) (pick : C → R)
    (ho : ∀ c, pick c ∉ U) (hm : ∀ c y, y ∉ U → w (pick c) c ≤ w y c)
    (ht : ∀ (r : K ↪ R) (c : K ↪ C),
      (∑ i, w (r i) (c i)) = ∑ i, w (Rows opt i) (Cols opt i) →
      support r c = support (Rows opt) (Cols opt))
    (hopt : ∀ (r : K ↪ R) (c : K ↪ C), (∑ i, w (Rows opt i) (Cols opt i)) ≤ ∑ i, w (r i) (c i))
    (hsel : price sel ((fun y c => w y.val c),fun c => w (pick c) c) ≤
      price opt ((fun y c => w y.val c),fun c => w (pick c) c)) :
    (pick (newCol sel), newCol sel) = (Rows opt (newSlot opt), newCol opt) := by
  classical
  have hcost := realizeOptimal opt sel w pick ho hm hopt hsel
  have he := ht _ _ hcost
  have mem : (pick (newCol sel),newCol sel) ∈ support (Rows opt) (Cols opt) := by
    rw [← he]
    apply Finset.mem_image.mpr
    exact ⟨newSlot sel, Finset.mem_univ _, by simp [fill_apply]⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
  have hslot : i = newSlot opt := by
    by_contra h
    have row : Rows opt i = pick (newCol sel) := congrArg Prod.fst hi
    exact ho _ (row ▸ opt.property.2 i h)
  subst i
  exact hi.symm

section Minimum
variable {A L Z : Type*}

/-- Finite minimization carries any column label of the winning candidate. -/
def choose (base : A) (score : A → ℝ) (label : A → L) : List A → ℝ × L
  | [] => (score base, label base)
  | x :: xs =>
    let tail := choose base score label xs
    if score x ≤ tail.1 then (score x,label x) else tail

theorem chooseAttains (base : A) (score : A → ℝ) (label : A → L) (xs : List A) :
    ∃ x ∈ base::xs, choose base score label xs = (score x,label x) := by
  induction xs with
  | nil => exact ⟨base,by simp,rfl⟩
  | cons x xs ih =>
    by_cases h : score x ≤ (choose base score label xs).1
    · exact ⟨x, by simp, by simp [choose,h]⟩
    · obtain ⟨y,hy,he⟩ := ih
      exact ⟨y, by simp only [List.mem_cons] at hy ⊢; tauto, by simpa [choose,h] using he⟩

theorem chooseLeast (base : A) (score : A → ℝ) (label : A → L) (xs : List A)
    (y : A) (hy : y ∈ base::xs) : (choose base score label xs).1 ≤ score y := by
  induction xs with
  | nil => simp only [List.mem_singleton] at hy; simpa [choose,hy]
  | cons x xs ih =>
    by_cases e : y = x
    · subst y
      by_cases h : score x ≤ (choose base score label xs).1
      · simp [choose,h]
      · simpa [choose,h] using (le_of_not_ge h)
    · have hy' : y ∈ base::xs := by simp only [List.mem_cons] at hy ⊢; tauto
      have ht := ih hy'
      by_cases h : score x ≤ (choose base score label xs).1
      · simpa [choose,h] using h.trans ht
      · simpa [choose,h] using ht

theorem measurableChoice [MeasurableSpace Z] [MeasurableSpace L] (base : A)
    (score : A → Z → ℝ) (hm : ∀ i, Measurable (score i)) (label : A → L) (xs : List A) :
    Measurable (fun z => choose base (fun i => score i z) label xs) := by
  induction xs with
  | nil => exact (hm base).prodMk measurable_const
  | cons x xs ih =>
    exact Measurable.ite (measurableSet_le (hm x) (measurable_fst.comp ih))
      ((hm x).prodMk measurable_const) ih

end Minimum

end WastlundObservedMatching

end

/- Source module: GhostRowCounts -/
noncomputable section
open Set

namespace WastlundGhostRowCounts

variable {K L R C : Type*}

theorem oneNew [Fintype K] [Fintype L] (hcard : Fintype.card L = Fintype.card K + 1)
    (old : K ↪ R) (new : L ↪ R) (hn : range old ⊆ range new) :
    ∃! j, new j ∉ range old := by
  classical
  let A := Finset.univ.map old
  let B := Finset.univ.map new
  have hA (r : R) : r ∈ A ↔ r ∈ range old := by simp [A,Set.mem_range]
  have hB (r : R) : r ∈ B ↔ r ∈ range new := by simp [B,Set.mem_range]
  have hsub : A ⊆ B := fun r h => (hB r).mpr (hn ((hA r).mp h))
  have hc : (B \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp [A,B,hcard]
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hc
  have hym : y ∈ B \ A := by rw [hy]; simp
  obtain ⟨j,hj⟩ := (hB _).mp (Finset.mem_sdiff.mp hym).1
  refine ⟨j, ?_, ?_⟩
  · intro h
    exact (Finset.mem_sdiff.mp hym).2 ((hA _).mpr (hj ▸ h))
  · intro i hi
    have hmem : new i ∈ B \ A := Finset.mem_sdiff.mpr
      ⟨(hB _).mpr ⟨i,rfl⟩, fun h => hi ((hA _).mp h)⟩
    rw [hy,Finset.mem_singleton] at hmem
    exact new.injective (hmem.trans hj.symm)

theorem nestedTemplate [Fintype K] [Fintype L] (hcard : Fintype.card L = Fintype.card K + 1)
    (old : K ↪ R) (new : L ↪ R) (cols : L ↪ C) (hn : range old ⊆ range new) :
    ∃ s : WastlundObservedMatching.Template L R C (range old),
      WastlundObservedMatching.Rows s = new ∧ WastlundObservedMatching.Cols s = cols := by
  classical
  obtain ⟨j,hj,hu⟩ := oneNew hcard old new hn
  have hs (a : L) (ha : a ≠ j) : new a ∈ range old := by
    by_contra h
    exact ha (hu a h)
  exact ⟨⟨(new,cols,j),hj,hs⟩,rfl,rfl⟩

def splitUsed (old : K ↪ R ⊕ C) :
    K ≃ {r : R // Sum.inl r ∈ range old} ⊕ {c : C // Sum.inr c ∈ range old} := by
  classical
  let G : ({r : R // Sum.inl r ∈ range old} ⊕ {c : C // Sum.inr c ∈ range old}) → range old :=
    Sum.elim (fun r => ⟨Sum.inl r.val,r.property⟩) (fun c => ⟨Sum.inr c.val,c.property⟩)
  have hG : Function.Bijective G := by
    constructor
    · intro x y h
      have hv := congrArg Subtype.val h
      cases x with
      | inl r =>
        cases y with
        | inl s => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hv))
        | inr c => cases hv
      | inr c =>
        cases y with
        | inl s => cases hv
        | inr d => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hv))
    · rintro ⟨v,hv⟩
      cases v with
      | inl r => exact ⟨Sum.inl ⟨r,hv⟩,rfl⟩
      | inr c => exact ⟨Sum.inr ⟨c,hv⟩,rfl⟩
  exact (Equiv.ofInjective old old.injective).trans (Equiv.ofBijective G hG).symm

theorem outsideCount [Fintype K] [Fintype R] [Fintype C] (old : K ↪ R ⊕ C)
    (hfit : Fintype.card K ≤ Fintype.card R) :
    Nat.card {r : R // Sum.inl r ∉ range old} =
      Fintype.card R - Fintype.card K + Nat.card {c : C // Sum.inr c ∈ range old} := by
  classical
  have hc := Fintype.card_congr (splitUsed old)
  rw [Fintype.card_sum] at hc
  let U : Set R := {r | Sum.inl r ∈ range old}
  have hu := Fintype.card_compl_set U
  have hfitU : Fintype.card U ≤ Fintype.card R := Fintype.card_subtype_le _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  change Fintype.card (↥Uᶜ) = _
  rw [hu]
  change Fintype.card K = Fintype.card U + Fintype.card {c : C // Sum.inr c ∈ range old} at hc
  omega

end WastlundGhostRowCounts

end

/- Source module: GhostOutsideEdge -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostOutsideEdge
open WastlundGhostPhysical WastlundGhostSwitch WastlundGhostStatistic WastlundGhostDeletion WastlundGhostEdge

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

theorem cloneUsed (s : Finset (Edge R C)) (hs : Legal s) (c : C) :
    Sum.inr c ∈ range (rows s hs) ↔ (none,c)∈s := by
  constructor
  · rintro ⟨⟨⟨o,d⟩,hd⟩,he⟩
    cases o with
    | none =>
      have e : d=c := Sum.inr.inj he
      exact e ▸ hd
    | some r => cases he
  · intro h
    exact ⟨⟨(none,c),h⟩,rfl⟩

theorem addOutside (s : Finset (Edge R C)) (hs : Legal s) (a : Edge R C)
    (hcol : ∀ e∈s,e.2 ≠ a.2) (hrow : rowId a ∉ range (rows s hs)) : Legal (insert a s) := by
  have oldRow (e : Edge R C) (he : e∈s) : rowId e ∈ range (rows s hs) := ⟨⟨e,he⟩,rfl⟩
  have sameRow (e f : Edge R C) (hn : e.1 ≠ none) (hh : e.1=f.1) : rowId e=rowId f := by
    rcases e with ⟨o,c⟩
    rcases f with ⟨q,d⟩
    change o=q at hh
    subst q
    cases o with
    | none => exact (hn rfl).elim
    | some r => rfl
  constructor
  · intro u v hu hv he
    obtain hu | hu := Finset.mem_insert.mp hu
    · subst u
      obtain h | h := Finset.mem_insert.mp hv
      · exact h.symm
      · exact (hcol v h he.symm).elim
    · obtain h | h := Finset.mem_insert.mp hv
      · subst v
        exact (hcol u hu he).elim
      · exact hs.col hu h he
  · intro u v hu hv hn he
    obtain hu | hu := Finset.mem_insert.mp hu
    · subst u
      obtain h | h := Finset.mem_insert.mp hv
      · exact h.symm
      · exact (hrow ((sameRow a v hn he).symm ▸ oldRow v h)).elim
    · obtain h | h := Finset.mem_insert.mp hv
      · subst v
        exact (hrow ((sameRow u a hn he) ▸ oldRow u hu)).elim
      · exact hs.row hu h hn he

/-- A proposed smaller support plus its eligible outside minimum in the
missing column b gives a cutoff determined entirely by the revealed data. -/
theorem observedCutoff (k : ℕ) (b : C) (p v : Finset (Edge R C)) (hp : p∈small k univ b)
    (a : Edge R C) (hc : a.2=b) (hr : rowId a ∉ range (rows p hp.1.1))
    (w : R → C → ℝ) (x : C → ℝ) (hv : best (family (k+1) univ) w x v) :
    amount w x v ≤ amount w x p + a.1.elim (x b) (fun r=>w r b) := by
  classical
  have avoid (e) (he : e∈p) : e.2 ≠ a.2 := hc ▸ hp.2 e he
  have ha : a∉p := fun h => avoid a h rfl
  have hs : insert a p ∈ family (k+1) univ :=
    ⟨addOutside p hp.1.1 a avoid hr,by simp [ha,hp.1.2.1],fun _ _ => mem_univ _⟩
  have h := hv.2 _ hs
  simpa only [amount, Finset.sum_insert ha,hc,add_comm] using h

theorem outsideColumn (p v : Finset (Edge R C)) (hp : Legal p) (hv : Legal v)
    (nest : range (rows p hp) ⊆ range (rows v hv)) (a : v) (ha : rows v hv a ∉ range (rows p hp)) :
    (none,a.val.2) ∉ p := by
  intro old
  have keep := (cloneUsed v hv _).mp (nest ((cloneUsed p hp _).mpr old))
  have eq := hv.col a.property keep rfl
  apply ha
  change rowId a.val ∈ _
  rw [eq]
  exact (cloneUsed p hp _).mpr old

/-- For nested physical matchings the change in ghost count is exactly the
label of their single additional augmented row. -/
theorem ghostChange (p v : Finset (Edge R C)) (hp : Legal p) (hv : Legal v)
    (card : v.card=p.card+1) (nest : range (rows p hp) ⊆ range (rows v hv)) :
    ∃ a : v, rows v hv a ∉ range (rows p hp) ∧ (none,a.val.2) ∉ p ∧
      (ghostColumns v).card = (ghostColumns p).card + if a.val.1=none then 1 else 0 := by
  classical
  have cc : Fintype.card (↥v)=Fintype.card (↥p)+1 := by simpa using card
  obtain ⟨a,ha,uniq⟩ := WastlundGhostRowCounts.oneNew cc (rows p hp) (rows v hv) nest
  have fresh := outsideColumn p v hp hv nest a ha
  refine ⟨a,ha,fresh,?_⟩
  have old (c : C) (he : (none,c)∈p) : (none,c)∈v :=
    (cloneUsed v hv c).mp (nest ((cloneUsed p hp c).mpr he))
  have new (c : C) (he : (none,c)∈v) (hn : (none,c)∉p) : (none,c)=a.val := by
    let j : v := ⟨(none,c),he⟩
    have outside : rows v hv j ∉ range (rows p hp) := fun h => hn ((cloneUsed p hp c).mp h)
    exact congrArg Subtype.val (uniq j outside)
  by_cases ghost : a.val.1=none
  · have identity : a.val=(none,a.val.2) := Prod.ext ghost rfl
    have sets : ghostColumns v=insert a.val.2 (ghostColumns p) := by
      ext c
      simp only [ghostColumns,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · intro h
        by_cases g : (none,c)∈p
        · exact Or.inr g
        · exact Or.inl (congrArg Prod.snd (new c h g))
      · rintro (hc | h)
        · subst c
          exact identity ▸ a.property
        · exact old _ h
    have nf : a.val.2 ∉ ghostColumns p := by simpa [ghostColumns] using fresh
    rw [sets,Finset.card_insert_of_notMem nf,if_pos ghost]
  · have sets : ghostColumns v=ghostColumns p := by
      ext c
      simp only [ghostColumns,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨fun h => ?_,old c⟩
      by_contra hn
      exact ghost (congrArg Prod.fst (new c h hn)).symm
    simp [sets,ghost]

end WastlundGhostOutsideEdge

end

/- Source module: GhostRacePartition -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostRacePartition
open WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic
open WastlundGhostEdge WastlundGhostMixed WastlundGhostFixedRace WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
abbrev P := Finset (Edge R C)
def level (F : Set (P (R:=R) (C:=C))) (d : ℕ) : Finset (P (R:=R) (C:=C)) :=
  Finset.univ.filter (fun p => p∈F ∧ (ghostColumns p).card=d)

theorem selectLevel (F : Set (P (R:=R) (C:=C))) (w : R → C → ℝ) (x : C → ℝ)
    (p : P) (hp : uniqueBest F w x p) (d : ℕ) (f : P (R:=R) (C:=C) → ℂ) :
    (∑ q ∈ level F d, if best F w x q then f q else 0)=
      if (ghostColumns p).card=d then f p else 0 := by
  classical
  by_cases hc : (ghostColumns p).card=d
  · have inc : p∈level F d := by simp [level,hp.1.1,hc]
    rw [if_pos hc,Finset.sum_eq_single p]
    · exact if_pos hp.1
    · intro q _ hne
      exact if_neg (fun h => hne (hp.2 q h))
    · intro hn
      exact (hn inc).elim
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro q hq
    apply if_neg
    intro h
    have he := hp.2 q h
    have hh := (Finset.mem_filter.mp hq).2.2
    exact hc (he ▸ hh)

theorem recordEq (F : Set (P (R:=R) (C:=C))) (w : R → C → ℝ) (x : C → ℝ)
    (p : P) (hp : uniqueBest F w x p) (d : ℕ) (z : ℂ) :
    recorded F w x z d = if (ghostColumns p).card=d then Complex.exp (z*(amount w x p:ℂ)) else 0 := by
  by_cases h : (ghostColumns p).card=d
  · rw [if_pos h]; exact onWinner z hp h
  · rw [if_neg h]
    apply absent
    rintro ⟨s,hs,hd⟩
    exact h ((congrArg (fun t => (ghostColumns t).card) (uniqueEq hp hs)).trans hd)

theorem oneBit (k : ℕ) (b : C) (w : R → C → ℝ) (x : C → ℝ) (hw : ∀ r c,0 ≤ w r c)
    (hx : ∀ c,0 ≤ x c) (p s : P) (hp : uniqueBest (small k univ b) w x p)
    (hs : uniqueBest (family (k+1) univ) w x s) :
    (ghostColumns s).card=(ghostColumns p).card ∨ (ghostColumns s).card=(ghostColumns p).card+1 := by
  have nest := WastlundGhostPhysicalNesting.physicalNested k univ b w x |amount w x s|
    (abs_nonneg _) hw hx p s hp hs.1 (le_abs_self _)
  have card : s.card=p.card+1 := by rw [hs.1.1.2.1,hp.1.1.1.2.1]
  obtain ⟨e,_,_,h⟩ := WastlundGhostOutsideEdge.ghostChange p s hp.1.1.1.1 hs.1.1.1 card nest
  by_cases g : e.val.1=none
  · exact Or.inr (by simpa only [if_pos g] using h)
  · exact Or.inl (by simpa only [if_neg g,Nat.add_zero] using h)

theorem sums (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (v : Board R C)
    (p s : P) (hp : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p)
    (hs : uniqueBest (family (k+1) univ) (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let w (r : R) (j : C) := (v j).2 r
    let x (j : C) := (v j).1
    (∑ q ∈ level F d, raw q F H z v)=mixed F H w x z d ∧
    (∑ q ∈ level F d, increment q F H z v)=
      if (ghostColumns p).card=d then recorded H w x z (d+1) else 0 := by
  dsimp only
  let F := small (R:=R) k univ b
  let H := family (R:=R) (k+1) (univ : Set C)
  let w (r : R) (j : C) := (v j).2 r
  let x (j : C) := (v j).1
  constructor
  · unfold raw mixed
    rw [selectLevel F w x p hp d (fun _ => fullValue H w x z), recordEq F w x p hp d 0]
    by_cases hd : (ghostColumns p).card=d <;> simp [hd,H,w,x]
  · unfold increment
    rw [selectLevel F w x p hp d (fun q => recorded H w x z ((ghostColumns q).card+1))]
    by_cases hd : (ghostColumns p).card=d <;> simp [hd,H,w,x]

end WastlundGhostRacePartition

end

/- Source module: GhostRaceDecomposition -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostRaceDecomposition
open WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic
open WastlundGhostEdge WastlundGhostMixed WastlundGhostFixedRace WastlundAdaptiveRace
open WastlundGhostRacePartition

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def incLevel (F H : Set (P (R:=R) (C:=C))) (z : ℂ) (d : ℕ) (v : Board R C) : ℂ :=
  ∑ q ∈ level F d, increment q F H z v

private theorem adjacent (i j d : ℕ) (V : ℂ) (h : j=i ∨ j=i+1) :
    (if j=d+1 then V else 0) =
      (if i=d then if j=d+1 then V else 0 else 0)+
      (if i=d+1 then V else 0)-(if i=d+1 then if j=d+2 then V else 0 else 0) := by
  rcases h with rfl | rfl <;> split_ifs <;> first | (exfalso; omega) | ring

private theorem zeroCount (i j : ℕ) (V : ℂ) (h : j=i ∨ j=i+1) :
    (if j=0 then V else 0) =
      (if i=0 then V else 0)-(if i=0 then if j=1 then V else 0 else 0) := by
  rcases h with rfl | rfl <;> split_ifs <;> first | (exfalso; omega) | ring

/-- Pointwise level balance. Its three contributions are the increments
from the old level and all configurations from the new level less its own
increments. Physical uniqueness excludes every other smaller support. -/
theorem balance (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (v : Board R C)
    (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1)
    (p s : P) (hp : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p)
    (hs : uniqueBest (family (k+1) univ) (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let w (r : R) (j : C) := (v j).2 r
    let x (j : C) := (v j).1
    recorded H w x z (d+1)=incLevel F H z d v+mixed F H w x z (d+1)-incLevel F H z (d+1) v ∧
    recorded H w x z 0=mixed F H w x z 0-incLevel F H z 0 v := by
  let F := small (R:=R) k univ b
  let H := family (R:=R) (k+1) (univ : Set C)
  let w (r : R) (j : C) := (v j).2 r
  let x (j : C) := (v j).1
  let V := Complex.exp (z*(amount w x s:ℂ))
  let i := (ghostColumns p).card
  let j := (ghostColumns s).card
  have hb : j=i ∨ j=i+1 := oneBit k b w x hw hx p s hp hs
  have hm (l : ℕ) : mixed F H w x z l = if i=l then V else 0 := by
    rw [mixed,recordEq F w x p hp l 0,fullWinner H w x z s hs]
    by_cases hi : i=l <;> simp [V,i] at hi ⊢ <;> simp [hi]
  have he (l : ℕ) : incLevel F H z l v =
      if i=l then if j=l+1 then V else 0 else 0 := by
    have e := (sums k b z l v p s hp hs).2
    rw [recordEq H w x s hs (l+1) z] at e
    exact e
  have hg (l : ℕ) : recorded H w x z l=if j=l then V else 0 := recordEq H w x s hs l z
  change recorded H w x z (d+1)=incLevel F H z d v+mixed F H w x z (d+1)-incLevel F H z (d+1) v ∧
    recorded H w x z 0=mixed F H w x z 0-incLevel F H z 0 v
  rw [hg,hg,he,he,he,hm,hm]
  exact ⟨adjacent i j d V hb,zeroCount i j V hb⟩

end WastlundGhostRaceDecomposition

end

/- Source module: GhostRaceIntegrability -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostRaceIntegrability
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostMixed
open WastlundGhostFixedRace WastlundAdaptiveRace WastlundGhostRacePartition
open WastlundGhostRaceDecomposition WastlundGhostBoardObservable WastlundGhostBoardRegroup
open WastlundGhostBoardMatchingLimit WastlundGhostBoardFubini

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

abbrev price (H : Set (P (R:=R) (C:=C))) (z : ℂ) (d : ℕ) (v : Board R C) :=
  recorded H (fun r j => (v j).2 r) (fun j => (v j).1) z d

abbrev mixture (F H : Set (P (R:=R) (C:=C))) (z : ℂ) (d : ℕ) (v : Board R C) :=
  mixed F H (fun r j => (v j).2 r) (fun j => (v j).1) z d

theorem endpointEvent (F : Set (P (R:=R) (C:=C))) (p : P) :
    MeasurableSet {v : Board R C | best F (fun r j => (v j).2 r) (fun j => (v j).1) p} :=
  jointBest (fun r c => (measurable_pi_apply r).comp (measurable_snd.comp (measurable_pi_apply c)))
    (fun c => measurable_fst.comp (measurable_pi_apply c)) F p

theorem rawIntegrable (μ : Measure (Board R C)) (F H : Set (P (R:=R) (C:=C))) (z : ℂ)
    (hi : ∀ d,Integrable (price H z d) μ) (p : P (R:=R) (C:=C)) : Integrable (raw p F H z) μ := by
  have hf : Integrable (fun v : Board R C => fullValue H (fun r j => (v j).2 r) (fun j => (v j).1) z) μ :=
    integrable_finsetSum _ fun d _ => hi d
  exact hf.indicator (endpointEvent F p)

theorem incIntegrable (μ : Measure (Board R C)) (F H : Set (P (R:=R) (C:=C))) (z : ℂ)
    (hi : ∀ d,Integrable (price H z d) μ) (p : P (R:=R) (C:=C)) : Integrable (increment p F H z) μ :=
  (hi ((ghostColumns p).card+1)).indicator (endpointEvent F p)

theorem levelIntegrable (μ : Measure (Board R C)) (F H : Set (P (R:=R) (C:=C))) (z : ℂ)
    (hi : ∀ d,Integrable (price H z d) μ) (d : ℕ) : Integrable (incLevel F H z d) μ :=
  integrable_finsetSum _ fun p _ => incIntegrable μ F H z hi p

theorem actualPrice {m n : ℕ} (F : WastlundGhostBoardMatchingLimit.Family m n) (z : ℂ)
    (d : ℕ) {q h : ℝ} (hq : 0 ≤ q) (ht : max z.re 0 * q < 1) (hh : 0 < h)
    (hc : WastlundGhostBoardMatchingLimit.ordinaryCompetitor F q) :
    Integrable (price F z d) (columnLaw m n h) := by
  have e := MeasurePreserving.symm (regroup m n) (regroupLaw m n hh)
  have hi := recordedIntegrable F z d hq ht hh hc
  have transported := (e.integrable_comp_emb (regroup m n).symm.measurableEmbedding).mpr hi
  change Integrable (recordedData F z d ∘ (regroup m n).symm) (columnLaw m n h)
  exact transported

end WastlundGhostRaceIntegrability

end

/- Source module: GhostBoardRace -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace WastlundGhostBoardRace

open WastlundExponentialMinimum WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C]

abbrev Outside {A : Type*} (S : A → Prop) := {i : A // ¬ S i}

abbrev ordinary (A : Type*) [Fintype A] := Measure.pi (fun _ : A => expMeasure 1)

def columnView (U : R → Prop) [DecidablePred U] (p : ℝ × (R → ℝ)) :
    ((Subtype U) → ℝ) × (ℝ × (Outside U → ℝ)) :=
  (fun j => p.2 j.val, p.1, fun j => p.2 j.val)

theorem swapFirst {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (τ : Measure D) [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving (fun p : A × B × D => (p.2.1,p.1,p.2.2))
      (μ.prod (ν.prod τ)) (ν.prod (μ.prod τ)) := by
  have h₁ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ ν τ)
  have h₂ := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id τ)
  exact (measurePreserving_prodAssoc ν μ τ).comp (h₂.comp h₁)

theorem splitColumn (U : R → Prop) [DecidablePred U] (a : ℝ) (ha : 0 < a) :
    MeasurePreserving (columnView U) (raceLaw a (fun _ : R => 1))
      ((ordinary (Subtype U)).prod (raceLaw a (fun _ : Outside U => 1))) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have h := measurePreserving_piEquivPiSubtypeProd (α := fun _ : R => ℝ)
    (fun _ => expMeasure (1:ℝ)) U
  exact (swapFirst (expMeasure a) (ordinary (Subtype U)) (ordinary (Outside U))).comp
    ((MeasurePreserving.id _).prod h)

abbrev Background (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] :=
  ((Subtype G) → ℝ × (R → ℝ)) × (Outside G → ((Subtype U) → ℝ))

def reveal (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (v : Board R C) :
    Background U G × Board (Outside U) (Outside G) :=
  ((fun j => v j.val, fun j i => (v j.val).2 i.val),
    fun j => ((v j.val).1,fun i => (v j.val).2 i.val))

abbrev backgroundLaw (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (a : ℝ) : Measure (Background U G) :=
  (boardLaw (Subtype G) a (fun _ : R => 1)).prod (Measure.pi fun _ : Outside G => ordinary (Subtype U))

/-- In the original augmented exponential board, all hidden clocks in eligible
columns split from the previously occupied rows and the ineligible columns. -/
theorem splitBoard (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (a : ℝ) (ha : 0 < a) :
    MeasurePreserving (reveal U G)
      (boardLaw C a (fun _ : R => 1))
      ((backgroundLaw U G a).prod (boardLaw (Outside G) a (fun _ : Outside U => 1))) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  let μ := raceLaw a (fun _ : R => 1)
  let ν := raceLaw a (fun _ : Outside U => 1)
  have hG := measurePreserving_piEquivPiSubtypeProd (α := fun _ : C => ℝ × (R → ℝ))
    (fun _ => μ) G
  have hU := measurePreserving_pi (fun _ : Outside G => μ)
    (fun _ => (ordinary (Subtype U)).prod ν) (fun _ => splitColumn U a ha)
  have hp := measurePreserving_arrowProdEquivProdArrow ((Subtype U) → ℝ) (ℝ × (Outside U → ℝ))
    (Outside G) (fun _ => ordinary (Subtype U)) (fun _ => ν)
  have ht := (MeasurePreserving.id (Measure.pi fun _ : (Subtype G) => μ)).prod (hp.comp hU)
  have ha' := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (Measure.pi fun _ : (Subtype G) => μ)
      (Measure.pi fun _ : Outside G => ordinary (Subtype U)) (Measure.pi fun _ : Outside G => ν))
  exact ha'.comp (ht.comp hG)


theorem selectedOriginal (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] [MeasurableSpace (Outside G)]
    [MeasurableSingletonClass (Outside G)] (a : ℝ) (ha : 0 < a)
    (select : Background U G × (Outside G → ℝ) → Outside G) (hs : Measurable select)
    (A : Set (Background U G × (Outside G → ℝ))) (hA : MeasurableSet A) :
    boardLaw C a (fun _ : R => 1)
      {v | let p := reveal U G v
           (p.1, observations p.2) ∈ A ∧ wins (select (p.1, observations p.2)) p.2} =
      ENNReal.ofReal (a/(a+Fintype.card (Outside U))) *
      boardLaw C a (fun _ : R => 1)
        {v | let p := reveal U G v
             (p.1, observations p.2) ∈ A} := by
  classical
  let O (p : Background U G × Board (Outside U) (Outside G)) := (p.1, observations p.2)
  have hm : Measurable O := measurable_fst.prodMk (measurableObs.comp measurable_snd)
  let W := {p : Background U G × Board (Outside U) (Outside G) | wins (select (O p)) p.2}
  have hw : MeasurableSet W := by
    have e : W = ⋃ c : Outside G, ((select ∘ O) ⁻¹' {c}) ∩ {p | wins c p.2} := by
      ext q
      simp [W]
    rw [e]
    exact MeasurableSet.iUnion fun c =>
      (((hs.comp hm) (measurableSet_singleton c)).inter ((measurableWin c).preimage measurable_snd))
  let M := boardLaw C a (fun _ : R => 1)
  let N := (backgroundLaw U G a).prod (boardLaw (Outside G) a (fun _ : Outside U => 1))
  have mapLaw : M.map (reveal U G) = N := (splitBoard U G a ha).map_eq
  have move (S : Set _) (hS : MeasurableSet S) : M (reveal U G ⁻¹' S) = N S := by
    rw [← mapLaw, Measure.map_apply (splitBoard U G a ha).measurable hS]
  change M (reveal U G ⁻¹' (O ⁻¹' A ∩ W)) = _ * M (reveal U G ⁻¹' (O ⁻¹' A))
  rw [move _ ((hm hA).inter hw), move _ (hm hA)]
  change N {p | (p.1, observations p.2) ∈ A ∧ wins (select (p.1, observations p.2)) p.2} =
    _ * N {p | (p.1, observations p.2) ∈ A}
  simpa [N] using selectedWinner (backgroundLaw U G a) a ha (fun _ : Outside U => (1:ℝ))
    (fun _ => zero_lt_one) select hs A hA

end WastlundGhostBoardRace

end

/- Source module: GhostWeightedRace -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace WastlundGhostWeightedRace
open WastlundAdaptiveRace WastlundGhostBoardRace

variable {R C : Type*} [Fintype R] [Fintype C]

def info (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (v : Board R C) : Background U G × (Outside G → ℝ) :=
  ((reveal U G v).1,observations (reveal U G v).2)

theorem measurableInfo (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] :
    Measurable (info U G) := by
  have hm := (splitBoard U G (1:ℝ) zero_lt_one).measurable
  exact (measurable_fst.comp hm).prodMk (measurableObs.comp (measurable_snd.comp hm))

theorem observedLaw (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    [MeasurableSpace (Outside G)] [MeasurableSingletonClass (Outside G)] (a : ℝ) (ha : 0<a)
    (choose : Background U G × (Outside G → ℝ) → Outside G) (hc : Measurable choose) :
    ((boardLaw C a (fun _ : R => 1)).restrict
      {v | wins (choose (info U G v)) (reveal U G v).2}).map (info U G) =
    ENNReal.ofReal (a/(a+Fintype.card (Outside U))) •
      (boardLaw C a (fun _ : R => 1)).map (info U G) := by
  ext A hA
  have hi := measurableInfo U G
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hi hA,
    Measure.map_apply hi hA,Measure.restrict_apply (hi hA)]
  exact selectedOriginal U G a ha choose hc A hA

theorem weighted (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    [MeasurableSpace (Outside G)] [MeasurableSingletonClass (Outside G)] (a : ℝ) (ha : 0<a)
    (choose : Background U G × (Outside G → ℝ) → Outside G) (hc : Measurable choose)
    (f : Background U G × (Outside G → ℝ) → ℂ) (hf : Measurable f) :
    (∫ v in {v | wins (choose (info U G v)) (reveal U G v).2}, f (info U G v)
      ∂boardLaw C a (fun _ : R => 1)) =
      (a/(a+Fintype.card (Outside U))) •
        ∫ v, f (info U G v) ∂boardLaw C a (fun _ : R => 1) := by
  have hi := measurableInfo U G
  rw [← integral_map hi.aemeasurable hf.aestronglyMeasurable,
    observedLaw U G a ha choose hc,integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg ha.le (by positivity)),
    integral_map hi.aemeasurable hf.aestronglyMeasurable]

end WastlundGhostWeightedRace

end

/- Source module: GhostObservedBoard -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostObservedBoard
open WastlundExponentialMinimum WastlundAdaptiveRace WastlundGhostBoardRace WastlundGhostWeightedRace

variable {R C : Type*} [Fintype R] [Fintype C]

abbrev Obs (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] :=
  Background U G × (Outside G → ℝ)

def ord (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (o : Obs U G) (r : Subtype U) (c : C) : ℝ :=
  if h : G c then (o.1.1 ⟨c,h⟩).2 r.val else o.1.2 ⟨c,h⟩ r

def gho (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (o : Obs U G) (c : Subtype G) : ℝ := (o.1.1 c).1

def out (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (o : Obs U G) (c : C) : ℝ :=
  if h : G c then firstTime ((o.1.1 ⟨c,h⟩).2 r₀.val,
    fun r : Outside U => (o.1.1 ⟨c,h⟩).2 r.val)
  else o.2 ⟨c,h⟩

theorem measOrd (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r : Subtype U) (c : C) : Measurable (fun o : Obs U G => ord U G o r c) := by
  unfold ord
  by_cases h : G c
  · simp only [dif_pos h]; fun_prop
  · simp only [dif_neg h]; fun_prop

theorem measGho (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (c : Subtype G) : Measurable (fun o : Obs U G => gho U G o c) := by unfold gho; fun_prop

theorem measOut (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (c : C) : Measurable (fun o : Obs U G => out U G r₀ o c) := by
  unfold out
  by_cases h : G c
  · simp only [dif_pos h]
    apply measurableTime.comp
    fun_prop
  · simp only [dif_neg h]; fun_prop

theorem observeOrd (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (v : Board R C) (r : Subtype U) (c : C) :
    ord U G (info U G v) r c=(v c).2 r.val := by by_cases h : G c <;> simp [ord,h,info,reveal]

theorem observeGho (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (v : Board R C) (c : Subtype G) : gho U G (info U G v) c=(v c.val).1 := rfl

theorem observeOut (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (v : Board R C) (c : C) :
    out U G r₀ (info U G v) c = if G c then
      firstTime ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val)
      else firstTime ((v c).1,fun r : Outside U => (v c).2 r.val) := by
  by_cases h : G c <;> simp [out,h,info,reveal,observations]

/-- Bounding all outside minima at once keeps disabled clone edges more
expensive than every observable replacement and every one-edge extension. -/
def cap (p : ℝ) (f : C → ℝ) := |p| + ∑ c, |f c| + 1

theorem capProperties (p : ℝ) (f : C → ℝ) (c : C) :
    0 ≤ cap p f ∧ f c < cap p f ∧ p+f c ≤ cap p f := by
  have h := Finset.single_le_sum (f:=fun j : C => |f j|) (fun j _ => abs_nonneg _) (Finset.mem_univ c)
  have hf := le_abs_self (f c)
  have hp := le_abs_self p
  have h₀ := abs_nonneg p
  have ht := Finset.sum_nonneg (s:=(Finset.univ : Finset C)) (fun j _ => abs_nonneg (f j))
  unfold cap
  constructor
  · linarith
  constructor <;> linarith

end WastlundGhostObservedBoard

end

/- Source module: GhostClockChoice -/
noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostClockChoice
open WastlundExponentialMinimum WastlundAdaptiveRace WastlundGhostBoardRace WastlundGhostWeightedRace
open WastlundGhostObservedBoard WastlundGhostCloneCost

variable {I R C : Type*} [Fintype I] [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def label (p : ℝ × (I → ℝ)) : Option I :=
  (Finset.exists_mem_eq_inf' (s:=Finset.univ) ⟨none,Finset.mem_univ _⟩
    (fun i : Option I => i.elim p.1 p.2)).choose

theorem attained (p : ℝ × (I → ℝ)) : (label p).elim p.1 p.2=firstTime p :=
  (Finset.exists_mem_eq_inf' (s:=Finset.univ) ⟨none,Finset.mem_univ _⟩
    (fun i : Option I => i.elim p.1 p.2)).choose_spec.2.symm

theorem clockLe (p : ℝ × (I → ℝ)) (i : Option I) : firstTime p ≤ i.elim p.1 p.2 :=
  Finset.inf'_le (fun j : Option I => j.elim p.1 p.2) (Finset.mem_univ i)

theorem ghostIff (p : ℝ × (I → ℝ)) (ht : ∀ i,p.1≠p.2 i) :
    label p=none ↔ ∀ i,p.1<p.2 i := by
  constructor
  · intro h i
    have he := attained p
    rw [h] at he
    exact lt_of_le_of_ne (he.trans_le (clockLe p (some i))) (ht i)
  · intro h
    cases q : label p with
    | none => rfl
    | some i =>
      have he := attained p
      rw [q] at he
      exact (not_lt_of_ge (he.trans_le (clockLe p none)) (h i)).elim

def used (U : R → Prop) (G : C → Prop) : R ⊕ C → Prop := Sum.elim U G

def outsideRow (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)
    (v : Board R C) (c : C) : R ⊕ C :=
  if G c then (label ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val)).elim
    (Sum.inl r₀.val) (fun r => Sum.inl r.val)
  else (label ((v c).1, fun r : Outside U => (v c).2 r.val)).elim
    (Sum.inr c) (fun r => Sum.inl r.val)

theorem genuinelyOutside (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (v : Board R C) (c : C) : ¬used U G (outsideRow U G r₀ v c) := by
  unfold outsideRow
  split
  · cases label ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val) with
    | none => exact r₀.property
    | some r => exact r.property
  · rename_i hg
    cases label ((v c).1,fun r : Outside U => (v c).2 r.val) with
    | none => exact hg
    | some r => exact r.property

theorem ordinaryCost (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (r : R) (c : C) :
    cost w x univ B (Sum.inl r) c=w r c := by simp [cost,allowed,WastlundGhostPhysical.physical]

theorem cloneCost (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (j c : C) :
    cost w x univ B (Sum.inr j) c=if j=c then x c else B+1 := by
  by_cases hj : j=c <;> simp [cost,allowed,WastlundGhostPhysical.physical,hj]

theorem priceObserved (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (v : Board R C) (B : ℝ) (c : C) :
    cost (fun r j => (v j).2 r) (fun j => (v j).1) univ B (outsideRow U G r₀ v c) c =
      out U G r₀ (info U G v) c := by
  rw [observeOut]
  unfold outsideRow
  by_cases h : G c
  · simp only [if_pos h]
    let p := ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val)
    have ht := attained p
    cases e : label p with
    | none =>
      rw [e] at ht
      rw [Option.elim_none,ordinaryCost]; exact ht
    | some j =>
      rw [e] at ht
      rw [Option.elim_some,ordinaryCost]; exact ht
  · simp only [if_neg h]
    let p := ((v c).1,fun r : Outside U => (v c).2 r.val)
    have ht := attained p
    cases e : label p with
    | none =>
      rw [e] at ht
      rw [Option.elim_none,cloneCost,if_pos rfl]; exact ht
    | some j =>
      rw [e] at ht
      rw [Option.elim_some,ordinaryCost]; exact ht

theorem cheapest (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (r₀ : Outside U) (v : Board R C) (B : ℝ) (bound : ∀ c,out U G r₀ (info U G v) c≤B)
    (c : C) (y : R ⊕ C) (hy : ¬used U G y) :
    out U G r₀ (info U G v) c ≤ cost (fun r j => (v j).2 r) (fun j => (v j).1) univ B y c := by
  cases y with
  | inl r =>
    rw [ordinaryCost,observeOut]
    by_cases g : G c
    · rw [if_pos g]
      exact clockLe _ (some (⟨r,hy⟩ : Outside U))
    · rw [if_neg g]
      exact clockLe _ (some (⟨r,hy⟩ : Outside U))
  | inr j =>
    rw [cloneCost]
    by_cases eq : j=c
    · subst j
      change ¬G c at hy
      rw [if_pos rfl,observeOut,if_neg hy]
      exact clockLe _ none
    · rw [if_neg eq]
      linarith [bound c]

end WastlundGhostClockChoice

end

/- Source module: GhostMatchingObservation -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostMatchingObservation

open WastlundGhostClockChoice WastlundGhostObservedBoard WastlundGhostWeightedRace
open WastlundGhostBoardRace WastlundAdaptiveRace WastlundObservedMatching

variable {R C K : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]

/-- The price of a previously used augmented row is exposed in every column.
A ghost clone can only serve its own column. -/
def known (B : Obs U G → ℝ) (s : {r : R ⊕ C // used U G r}) (c : C) (o : Obs U G) : ℝ :=
  match s with
  | ⟨.inl r,h⟩ => ord U G o ⟨r,h⟩ c
  | ⟨.inr d,h⟩ => if d=c then gho U G o ⟨d,h⟩ else B o+1

theorem measurableKnown (B : Obs U G → ℝ) (hB : Measurable B)
    (s : {r : R ⊕ C // used U G r}) (c : C) : Measurable (known U G B s c) := by
  rcases s with ⟨r | j,h⟩
  · exact measOrd U G ⟨r,h⟩ c
  · change Measurable (fun o => if j=c then gho U G o ⟨j,h⟩ else B o+1)
    by_cases e : j=c
    · simpa only [if_pos e] using measGho U G ⟨j,h⟩
    · simp only [if_neg e]
      fun_prop

theorem actualKnown (B : Obs U G → ℝ) (s : {r : R ⊕ C // used U G r}) (c : C)
    (v : Board R C) :
    known U G B s c (info U G v)=WastlundGhostCloneCost.cost
      (fun r j => (v j).2 r) (fun j => (v j).1) univ (B (info U G v)) s.val c := by
  rcases s with ⟨r | j,h⟩
  · rw [ordinaryCost]; exact observeOrd U G v ⟨r,h⟩ c
  · rw [cloneCost]
    by_cases e : j=c
    · subst c
      exact (if_pos rfl).trans ((observeGho U G v ⟨j,h⟩).trans (if_pos rfl).symm)
    · simp only [known,if_neg e]

variable (r₀ : Outside U)

/-- Assemble the observations for a fixed old support. All padding costs
are determined by the same observed data as the old matching price. -/
def data (r : K ↪ R ⊕ C) (hr : ∀ y, y ∈ range r → used U G y) (B : Obs U G → ℝ)
    (o : Obs U G) : Information (range r) C :=
  (fun a c => known U G B ⟨a.val,hr a.val a.property⟩ c o, out U G r₀ o)

theorem measurableData (r : K ↪ R ⊕ C) (hr : ∀ y, y ∈ range r → used U G y)
    (B : Obs U G → ℝ) (hB : Measurable B) : Measurable (data U G r₀ r hr B) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro y
    apply measurable_pi_lambda
    intro c
    exact measurableKnown U G B hB _ c
  · apply measurable_pi_lambda
    intro c
    exact measOut U G r₀ c

theorem actualData (r : K ↪ R ⊕ C) (hr : ∀ y, y ∈ range r → used U G y)
    (B : Obs U G → ℝ) (v : Board R C) :
    data U G r₀ r hr B (info U G v) =
    ((fun a c => WastlundGhostCloneCost.cost (fun r j => (v j).2 r) (fun j => (v j).1)
      univ (B (info U G v)) a.val c), fun c =>
      WastlundGhostCloneCost.cost (fun r j => (v j).2 r) (fun j => (v j).1)
      univ (B (info U G v)) (outsideRow U G r₀ v c) c) := by
  apply Prod.ext
  · funext a c
    exact actualKnown U G B _ c v
  · funext c
    exact (priceObserved U G r₀ v _ c).symm

/-- Restrict reported costs to the board with the distinguished column removed. -/
def restrict {A : Set (R ⊕ C)} (b : C) (v : Information A C) : Information A {c : C // c ≠ b} :=
  (fun a c => v.1 a c.val,fun c => v.2 c.val)

theorem measurableRestrict {A : Set (R ⊕ C)} (b : C) :
    Measurable (restrict (A:=A) b) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda; intro y
    apply measurable_pi_lambda; intro c
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · apply measurable_pi_lambda; intro c
    exact (measurable_pi_apply _).comp measurable_snd

/-- Testing one old matching for optimality is measurable using only the
revealed rows, revealed ghost columns and outside minima. -/
theorem measurableOldEvent [Fintype K] (r : K ↪ R ⊕ C)
    (hr : ∀ y, y ∈ range r → used U G y) (b : C) (c : K ↪ {j : C // j ≠ b})
    (B : Obs U G → ℝ) (hB : Measurable B) :
    MeasurableSet {o : Obs U G | smallTest r c (restrict b (data U G r₀ r hr B o))} :=
  (measurableSmallTest r c).preimage ((measurableRestrict b).comp (measurableData U G r₀ r hr B hB))

/-- The reported optimum test recovers ordinary optimality on the cloned
board at its observed finite cutoff, even when a potential new row is a ghost. -/
theorem actualOldEvent [Fintype K] [Nonempty K] (r : K ↪ R ⊕ C)
    (hr : ∀ y, y ∈ range r ↔ used U G y) (b : C) (c : K ↪ {j : C // j ≠ b})
    (B : Obs U G → ℝ) (v : Board R C) (bound : ∀ j,out U G r₀ (info U G v) j ≤ B (info U G v)) :
    smallTest r c (restrict b (data U G r₀ r (fun y => (hr y).mp) B (info U G v))) ↔
      ∀ (r' : K ↪ R ⊕ C) (c' : K ↪ {j : C // j ≠ b}),
      (∑ i, WastlundGhostCloneCost.cost (fun a j => (v j).2 a) (fun j => (v j).1)
        univ (B (info U G v)) (r i) (c i).val) ≤
      ∑ i, WastlundGhostCloneCost.cost (fun a j => (v j).2 a) (fun j => (v j).1)
        univ (B (info U G v)) (r' i) (c' i).val := by
  rw [actualData]
  apply smallOptimality r c
    (fun y (j : {z : C // z ≠ b}) => WastlundGhostCloneCost.cost
      (fun a d => (v d).2 a) (fun d => (v d).1) univ (B (info U G v)) y j.val)
    (fun j : {z : C // z ≠ b} => outsideRow U G r₀ v j.val)
  · intro j h
    exact genuinelyOutside U G r₀ v j.val ((hr _).mp h)
  · intro j y hy
    rw [priceObserved]
    exact cheapest U G r₀ v _ bound j.val y (fun h => hy ((hr y).mpr h))

end WastlundGhostMatchingObservation

end

/- Source module: GhostTemplateWinner -/
noncomputable section
open Set
open scoped BigOperators
namespace WastlundGhostTemplateWinner

open WastlundObservedMatching WastlundGhostPhysical WastlundGhostDecodedRows
open WastlundGhostCloneCost WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostEdge

variable {K R C : Type*} [Fintype K] [DecidableEq R] [DecidableEq C]

/-- The physical support of a legal cloned matching retains all of the
augmented row and column coordinates, even in the presence of ghost edges. -/
theorem recoverSupport (r : K ↪ R ⊕ C) (c : K ↪ C) (hr : respects r c) :
    support r c=(edges r c).image (fun e => (rowId e,e.2)) := by
  classical
  ext v
  simp only [support,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨physical (r i) (c i),Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    change (rowId (physical (r i) (c i)),c i)=v
    rw [idEmbed r c hr i]
    exact hi
  · rintro ⟨e,he,eq⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp he
    refine ⟨i,?_⟩
    rw [← eq,← hi]
    exact Prod.ext (idEmbed r c hr i).symm rfl

/-- Every cloned optimal pair has exactly the unique physical winner's
augmented support. This supplies the edge-identity hypothesis for a selected
observable template and uses only actual physical uniqueness. -/
theorem fullUnique (k : ℕ) (S : Set C) (r : K ↪ R ⊕ C) (c : K ↪ C)
    (hc : Fintype.card K=k) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ r c,0 ≤ w r c) (hx : ∀ c,0 ≤ x c)
    (v : Finset (Edge R C)) (hv : uniqueBest (family k S) w x v)
    (bound : amount w x v ≤ B) (eq : (∑ j,cost w x S B (r j) (c j))=amount w x v) :
    support r c=v.image (fun e => (rowId e,e.2)) := by
  classical
  have hallowed : ∀ j, allowed S (r j) (c j) := by
    by_contra h
    exact (not_lt_of_ge (eq.le.trans bound)) (penaltyExceeds S r c w x B hB hw hx h)
  obtain ⟨hr,hen⟩ := respectsEnabled S r c hallowed
  have he : edges r c ∈ family k S := ⟨edges_legal _ _ hr,(edgesCard _ _).trans hc,hen⟩
  have hprice := (physicalScore S r c hallowed w x B).symm.trans eq
  have hwin : best (family k S) w x (edges r c) :=
    ⟨he,fun t ht => hprice.le.trans (hv.1.2 t ht)⟩
  rw [recoverSupport r c hr,hv.2 _ hwin]

/-- A fixed enumeration of the optimal support attains the same cloned
physical price and the same augmented support as any other optimum. -/
theorem enumeratedScore (v : Finset (Edge R C)) (hv : Legal v) (S : Set C) (he : enabled S v)
    (E : K ≃ (↥v)) (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) :
    (∑ i,cost w x S B (rows v hv (E i)) (cols v hv (E i)))=amount w x v :=
  (Equiv.sum_comp E (fun j : v => cost w x S B (rows v hv j) (cols v hv j))).trans
    (scoreRows v hv S he w x B)

end WastlundGhostTemplateWinner

end

/- Source module: GhostTemplateObservation -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WastlundGhostTemplateObservation

open WastlundObservedMatching WastlundGhostClockChoice WastlundGhostObservedBoard
open WastlundGhostMatchingObservation WastlundGhostWeightedRace WastlundGhostBoardRace
open WastlundAdaptiveRace

variable {R C K J : Type*} [Fintype R] [Fintype C] [Fintype K] [Fintype J]
variable [DecidableEq R] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)
variable (r : K ↪ R ⊕ C) (hr : ∀ y, y ∈ range r → used U G y)
variable (B : Obs U G → ℝ)

abbrev Candidates (r : K ↪ R ⊕ C) := Template J (R ⊕ C) C (range r)

def summary (base : Candidates (J:=J) r) (o : Obs U G) : ℝ × C := by
  classical
  letI : Fintype (Candidates (J:=J) r) := Fintype.ofFinite _
  exact choose base (fun s => price s (data U G r₀ r hr B o)) newCol Finset.univ.toList

theorem measurableSummary (base : Candidates (J:=J) r) (hB : Measurable B) :
    Measurable (summary U G r₀ r hr B base) := by
  classical
  unfold summary
  apply measurableChoice
  intro s
  exact (measurablePrice s).comp (measurableData U G r₀ r hr B hB)

theorem attains (base : Candidates (J:=J) r) (o : Obs U G) :
    ∃ s : Candidates (J:=J) r,
      summary U G r₀ r hr B base o = (price s (data U G r₀ r hr B o),newCol s) ∧
      ∀ t : Candidates (J:=J) r, price s (data U G r₀ r hr B o) ≤ price t (data U G r₀ r hr B o) := by
  classical
  unfold summary
  letI : Fintype (Candidates (J:=J) r) := Fintype.ofFinite _
  let f (s : Candidates (J:=J) r) := price s (data U G r₀ r hr B o)
  let l := (Finset.univ : Finset (Candidates (J:=J) r)).toList
  obtain ⟨s,_,he⟩ := chooseAttains base f newCol l
  refine ⟨s,he,fun t => ?_⟩
  have ht : t ∈ base::l := List.mem_cons_of_mem _ (by simp [l])
  exact (congrArg Prod.fst he).symm.le.trans (chooseLeast base f newCol l t ht)

def select (b : Outside G) (base : Candidates (J:=J) r) (o : Obs U G) : Outside G :=
  let c := (summary U G r₀ r hr B base o).2
  if h : G c then b else ⟨c,h⟩

theorem measurableSelect (b : Outside G) (base : Candidates (J:=J) r) (hB : Measurable B) :
    Measurable (select U G r₀ r hr B b base) := by
  let clip (c : C) : Outside G := if h : G c then b else ⟨c,h⟩
  have hc : Measurable clip := measurable_of_countable _
  exact hc.comp (measurable_snd.comp (measurableSummary U G r₀ r hr B base hB))

/-- The estimated full price and the column of the unique new physical
edge are functions of exposed costs and surviving outside minima alone. -/
theorem optimalPair (base opt : Candidates (J:=J) r) (v : Board R C)
    (hr' : ∀ y, used U G y → y ∈ range r)
    (bound : ∀ c,out U G r₀ (info U G v) c ≤ B (info U G v))
    (σ : (R ⊕ C) → C → ℝ)
    (hσ : σ = WastlundGhostCloneCost.cost (fun a j => (v j).2 a) (fun j => (v j).1)
      univ (B (info U G v)))
    (ht : ∀ (r' : J ↪ R ⊕ C) (c : J ↪ C),
      (∑ i,σ (r' i) (c i))=(∑ i,σ (Rows opt i) (Cols opt i)) →
      support r' c=support (Rows opt) (Cols opt))
    (hopt : ∀ (r' : J ↪ R ⊕ C) (c : J ↪ C),
      (∑ i,σ (Rows opt i) (Cols opt i)) ≤ ∑ i,σ (r' i) (c i)) :
    (summary U G r₀ r hr B base (info U G v)).1=(∑ i,σ (Rows opt i) (Cols opt i)) ∧
    (outsideRow U G r₀ v (summary U G r₀ r hr B base (info U G v)).2,
      (summary U G r₀ r hr B base (info U G v)).2)=(Rows opt (newSlot opt),newCol opt) := by
  let pick := outsideRow U G r₀ v
  let o := info U G v
  have ho (c : C) : pick c ∉ range r := fun h => genuinelyOutside U G r₀ v c (hr _ h)
  have hm (c : C) (y : R ⊕ C) (hy : y ∉ range r) : σ (pick c) c ≤ σ y c := by
    rw [hσ]
    rw [show pick c=outsideRow U G r₀ v c from rfl,priceObserved]
    exact cheapest U G r₀ v _ bound c y (fun h => hy (hr' y h))
  have hdata : data U G r₀ r hr B o=((fun y c => σ y.val c),fun c=>σ (pick c) c) := by
    rw [hσ]
    exact actualData U G r₀ r hr B v
  obtain ⟨sel,he,hle⟩ := attains U G r₀ r hr B base o
  change (summary U G r₀ r hr B base o).1=_ ∧ (pick (summary U G r₀ r hr B base o).2,_)=_
  rw [he]
  have h := hle opt
  rw [hdata] at h ⊢
  exact ⟨(fillPrice sel σ pick ho).symm.trans (realizeOptimal opt sel σ pick ho hm hopt h),
    selectedEdge opt sel σ pick ho hm ht hopt h⟩

end WastlundGhostTemplateObservation

end

/- Source module: GhostSmallObservation -/
noncomputable section
open Set
open scoped BigOperators
namespace WastlundGhostSmallObservation

open WastlundGhostPhysical WastlundGhostDecodedRows WastlundGhostCloneCost
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostEdge

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- The partial physical assignment on the deleted board takes values in its
actual surviving column set. -/
def survivingCols (k : ℕ) (S : Set C) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k S b) :
    p ↪ {c : C // c ≠ b} :=
  ⟨fun i => ⟨(cols p hp.1.1 i),hp.2 i.val i.property⟩,
    fun _ _ h => (cols p hp.1.1).injective (congrArg Subtype.val h)⟩

/-- Optimality of a legal support on the deleted physical board is equivalent
to comparing its cloned cost to all ordinary embeddings of the same size. -/
theorem cloneIff (k : ℕ) (S : Set C) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k S b)
    (w : R → C → ℝ) (x : C → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ r c,0 ≤ w r c) (hx : ∀ c,0 ≤ x c) (bound : amount w x p ≤ B) :
    best (small k S b) w x p ↔
      ∀ (r : p ↪ R ⊕ C) (c : p ↪ {j : C // j ≠ b}),
        (∑ i,cost w x S B (rows p hp.1.1 i) (survivingCols k S b p hp i).val) ≤
        ∑ i,cost w x S B (r i) (c i).val := by
  classical
  have pscore : (∑ i,cost w x S B (rows p hp.1.1 i) (survivingCols k S b p hp i).val) =
      amount w x p := scoreRows p hp.1.1 S hp.1.2.2 w x B
  constructor
  · intro h r c
    rw [pscore]
    let c' : p ↪ C := c.trans ⟨Subtype.val,Subtype.val_injective⟩
    by_cases hle : (∑ i,cost w x S B (r i) (c' i)) ≤ B
    · obtain ⟨hl,he,hprice⟩ := decodeBelow S r c' w x B hB hw hx hle
      have avoid (e) (hmem : e ∈ edges r c') : e.2 ≠ b := by
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hmem
        have hc : c' j=e.2 := congrArg Prod.snd hj
        exact hc ▸ (c j).property
      have mem : edges r c' ∈ small k S b :=
        ⟨⟨hl,(edgesCard _ _).trans (by simpa using hp.1.2.1),he⟩,avoid⟩
      exact (h.2 _ mem).trans_eq hprice.symm
    · exact bound.trans (le_of_lt (lt_of_not_ge hle))
  · intro test
    refine ⟨hp,?_⟩
    intro t ht
    let E : (↥p) ≃ (↥t) := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; rw [hp.1.2.1,ht.1.2.1])
    have h := test (E.toEmbedding.trans (rows t ht.1.1)) (E.toEmbedding.trans (survivingCols k S b t ht))
    rw [pscore] at h
    exact h.trans_eq ((Equiv.sum_comp E (fun i : t => cost w x S B (rows t ht.1.1 i)
      (cols t ht.1.1 i))).trans (scoreRows t ht.1.1 S ht.1.2.2 w x B))

/-- The zero-rank deleted optimizer has empty physical support. -/
theorem emptyOptimal (b : C) (S : Set C) (w : R → C → ℝ) (x : C → ℝ)
    (p : Finset (Edge R C)) (hp : p ∈ small 0 S b) : best (small 0 S b) w x p := by
  refine ⟨hp,?_⟩
  intro t ht
  rw [Finset.card_eq_zero.mp hp.1.2.1,Finset.card_eq_zero.mp ht.1.2.1]

end WastlundGhostSmallObservation

end

/- Source module: GhostObservedCap -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace WastlundGhostObservedCap

open WastlundGhostClockChoice WastlundGhostObservedBoard WastlundGhostWeightedRace WastlundGhostBoardRace
open WastlundAdaptiveRace WastlundGhostPhysical WastlundGhostDecodedRows WastlundGhostCloneCost
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostEdge
open WastlundGhostMatchingObservation WastlundGhostOutsideEdge WastlundGhostSmallObservation
open WastlundObservedMatching

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)

def oldPrice (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) (o : Obs U G) : ℝ :=
  ∑ i : p, known U G (fun _ => 0) ⟨rows p lp i,(hr _).mp ⟨i,rfl⟩⟩ (cols p lp i) o

theorem measurableOldPrice (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) : Measurable (oldPrice U G p lp hr) := by
  apply Finset.measurable_sum
  intro i _
  exact measurableKnown U G _ measurable_const _ _

theorem oldPrice_eq (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) (v : Board R C) :
    oldPrice U G p lp hr (info U G v)=amount (fun r j => (v j).2 r) (fun j => (v j).1) p := by
  unfold oldPrice
  calc
    _ = ∑ i : p, cost (fun r j => (v j).2 r) (fun j => (v j).1) univ 0
      (rows p lp i) (cols p lp i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact actualKnown U G (fun _ => 0) _ _ v
    _ = _ := scoreRows p lp univ (fun _ _ => mem_univ _) _ _ _

def cutoff (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) (o : Obs U G) : ℝ :=
  cap (oldPrice U G p lp hr o) (out U G r₀ o)

theorem measurableCutoff (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) : Measurable (cutoff U G r₀ p lp hr) := by
  unfold cutoff cap
  apply Measurable.add _ measurable_const
  apply Measurable.add (measurableOldPrice U G p lp hr).abs
  apply Finset.measurable_sum
  intro c _
  exact (measOut U G r₀ c).abs

theorem cutoff_old (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) (v : Board R C) :
    amount (fun r j => (v j).2 r) (fun j => (v j).1) p ≤ cutoff U G r₀ p lp hr (info U G v) := by
  rw [← oldPrice_eq U G p lp hr v]
  unfold cutoff cap
  linarith [le_abs_self (oldPrice U G p lp hr (info U G v)),
    Finset.sum_nonneg (s:=(Finset.univ : Finset C)) (fun j _ => abs_nonneg (out U G r₀ (info U G v) j))]

/-- An attained outside clock yields a legal physical edge at the observed
column. Ghost-clone indices stay attached to their own column. -/
theorem outsideRespects (v : Board R C) (c d : C) (h : outsideRow U G r₀ v c=Sum.inr d) : d=c := by
  unfold outsideRow at h
  by_cases g : G c
  · rw [if_pos g] at h
    cases e : label ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val) with
    | none => simp only [e,Option.elim_none] at h; cases h
    | some r => simp only [e,Option.elim_some] at h; cases h
  · rw [if_neg g] at h
    cases e : label ((v c).1,fun r : Outside U => (v c).2 r.val) with
    | none =>
      simp only [e,Option.elim_none] at h
      exact (Sum.inr.inj h).symm
    | some r => simp only [e,Option.elim_some] at h; cases h

theorem fullBound (k : ℕ) (b : C) (p s : Finset (Edge R C))
    (hp : p ∈ small k univ b) (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y)
    (v : Board R C) (hs : best (family (k+1) univ)
      (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    amount (fun r j => (v j).2 r) (fun j => (v j).1) s ≤ cutoff U G r₀ p hp.1.1 hr (info U G v) := by
  let y := outsideRow U G r₀ v b
  let a := physical y b
  have ha : allowed (univ : Set C) y b := fun j h => ⟨outsideRespects U G r₀ v b j h,mem_univ _⟩
  have hi : rowId a=y := by
    cases ey : y with
    | inl r => simp [a,ey,physical,rowId]
    | inr d =>
      have h := (ha d ey).1
      simp [a,ey,physical,rowId,h]
  have ho : rowId a ∉ range (rows p hp.1.1) := by
    rw [hi]
    exact fun h => genuinelyOutside U G r₀ v b ((hr y).mp h)
  have hc := observedCutoff k b p s hp a rfl ho _ _ hs
  have hprice : a.1.elim (v b).1 (fun r => (v b).2 r) = out U G r₀ (info U G v) b := by
    have h := priceObserved U G r₀ v (0:ℝ) b
    change cost _ _ _ _ y b = _ at h
    simpa [cost,ha,a] using h
  rw [hprice,← oldPrice_eq U G p hp.1.1 hr v] at hc
  exact hc.trans (capProperties _ _ b).2.2

theorem actualSmall [Nonempty C] (k : ℕ) (b : C) (p : Finset (Edge R C)) [Nonempty (↥p)]
    (hp : p ∈ small k univ b) (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y)
    (v : Board R C) (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1) :
    smallTest (rows p hp.1.1) (survivingCols k univ b p hp)
      (restrict b (data U G r₀ (rows p hp.1.1) (fun y => (hr y).mp)
        (cutoff U G r₀ p hp.1.1 hr) (info U G v))) ↔
      best (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p := by
  have hb := capProperties (oldPrice U G p hp.1.1 hr (info U G v)) (out U G r₀ (info U G v))
  rw [actualOldEvent U G r₀ _ hr _ _ _ _ (fun j => (hb j).2.1.le)]
  exact (cloneIff k univ b p hp _ _ _ (hb b).1 hw hx (cutoff_old U G r₀ p hp.1.1 hr v)).symm

end WastlundGhostObservedCap

end

/- Source module: GhostPhysicalSelector -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WastlundGhostPhysicalSelector

open WastlundObservedMatching WastlundGhostPhysical WastlundGhostDecodedRows
open WastlundGhostCloneCost WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostEdge
open WastlundGhostRowCounts WastlundGhostTemplateWinner WastlundGhostTemplateObservation
open WastlundGhostPrivateRow WastlundGhostObservedCap WastlundGhostPhysicalNesting
open WastlundGhostClockChoice WastlundGhostBoardRace WastlundGhostWeightedRace WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)
variable (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
variable (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y)

def initial : Candidates (J:=Option (↥p)) (rows p hp.1.1) := by
  let old := rows p hp.1.1
  let outside : R ⊕ C := Sum.inl r₀.val
  have ho : outside ∉ range old := fun h => r₀.property ((hr outside).mp h)
  let r : Option (↥p) ↪ (R ⊕ C) :=
    { toFun := fun i => i.elim outside old
      inj' := by
        rintro (_|i) (_|j) h
        · rfl
        · exact (ho ⟨j,h.symm⟩).elim
        · exact (ho ⟨i,h⟩).elim
        · exact congrArg some (old.injective h) }
  let c := extendCols (cols p hp.1.1) b (fun i => hp.2 i.val i.property)
  refine ⟨(r,c,none), ho,?_⟩
  rintro (_|i) h
  · exact (h rfl).elim
  · exact ⟨i,rfl⟩

/-- Fixed a smaller optimizer, the exposed statistic and selected outside
column recover the full optimum price and the actual added physical edge.
The column and its ghost winner can therefore enter the independence law. -/
theorem physical (v : Board R C) (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1)
    (hsmall : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p)
    (s : Finset (Edge R C)) (hfull : uniqueBest (family (k+1) univ)
      (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    let B := cutoff U G r₀ p hp.1.1 hr
    let result := summary U G r₀ (rows p hp.1.1) (fun y => (hr y).mp) B
      (initial U G r₀ k b p hp hr) (info U G v)
    result.1=amount (fun r j => (v j).2 r) (fun j => (v j).1) s ∧
    ∃ e : s, rows s hfull.1.1.1 e ∉ range (rows p hp.1.1) ∧
      result.2 = e.val.2 ∧ outsideRow U G r₀ v result.2 = rowId e.val := by
  classical
  let J := Option (↥p)
  let old := rows p hp.1.1
  let B := cutoff U G r₀ p hp.1.1 hr
  let o := info U G v
  let w (r : R) (c : C) := (v c).2 r
  let x (c : C) := (v c).1
  let σ := cost w x univ (B o)
  have hsB := fullBound U G r₀ k b p s hp hr v hfull.1
  have hcap := WastlundGhostObservedBoard.capProperties (oldPrice U G p hp.1.1 hr o)
    (WastlundGhostObservedBoard.out U G r₀ o)
  have nest := physicalNested k univ b w x (B o) (hcap b).1 hw hx p s hsmall hfull.1 hsB
  have cardJ : Fintype.card J=k+1 := by simp [J,hp.1.2.1]
  let E : J ≃ (↥s) := Fintype.equivOfCardEq (by rw [cardJ,Fintype.card_coe,hfull.1.1.2.1])
  let nrow := E.toEmbedding.trans (rows s hfull.1.1.1)
  let ncol := E.toEmbedding.trans (cols s hfull.1.1.1)
  have ne : range old ⊆ range nrow := by
    rintro y hy
    obtain ⟨j,hj⟩ := nest hy
    exact ⟨E.symm j,by simpa [nrow] using hj⟩
  obtain ⟨t,htR,htC⟩ := nestedTemplate (by simp [J]) old nrow ncol ne
  have sc : (∑ i,σ (Rows t i) (Cols t i))=amount w x s := by
    rw [htR,htC]
    exact enumeratedScore s hfull.1.1.1 univ hfull.1.1.2.2 E w x (B o)
  have ho (r : J ↪ R ⊕ C) (c : J ↪ C) :
      (∑ i,σ (Rows t i) (Cols t i)) ≤ ∑ i,σ (r i) (c i) :=
    sc.le.trans (fullCertificate (k+1) univ r c cardJ w x (B o) (hcap b).1 hw hx s hfull.1 hsB)
  have hu (r : J ↪ R ⊕ C) (c : J ↪ C)
      (he : (∑ i,σ (r i) (c i))=∑ i,σ (Rows t i) (Cols t i)) :
      support r c=support (Rows t) (Cols t) :=
    (fullUnique (k+1) univ r c cardJ w x (B o) (hcap b).1 hw hx s hfull hsB (he.trans sc)).trans
      (fullUnique (k+1) univ (Rows t) (Cols t) cardJ w x (B o) (hcap b).1 hw hx s hfull hsB sc).symm
  obtain ⟨price,edge⟩ := optimalPair U G r₀ old (fun y => (hr y).mp) B
    (initial U G r₀ k b p hp hr) t v (fun y => (hr y).mpr)
    (fun c => (hcap c).2.1.le) σ rfl hu ho
  refine ⟨price.trans sc,E (newSlot t),?_,?_,?_⟩
  · have ho := t.property.1
    change Rows t (newSlot t) ∉ range old at ho
    rwa [htR] at ho
  · have hc := congrArg Prod.snd edge
    change _ = Cols t (newSlot t) at hc
    rwa [htC] at hc
  · have hr' := congrArg Prod.fst edge
    change _ = Rows t (newSlot t) at hr'
    rwa [htR] at hr'

end WastlundGhostPhysicalSelector

end

/- Source module: GhostSelectedMark -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace WastlundGhostSelectedMark

open WastlundObservedMatching WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch
open WastlundGhostStatistic WastlundGhostEdge WastlundGhostRowCounts WastlundGhostTemplateObservation
open WastlundGhostObservedCap WastlundGhostPhysicalNesting WastlundGhostOutsideEdge
open WastlundGhostClockChoice WastlundGhostBoardRace WastlundGhostWeightedRace WastlundAdaptiveRace
open WastlundGhostPhysicalSelector

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)

theorem calledGhost (v : Board R C) (c : C) (good : ¬G c) (ht : ∀ i : Outside U,(v c).1 ≠ (v c).2 i.val) :
    outsideRow U G r₀ v c = Sum.inr c ↔ wins (⟨c,good⟩ : Outside G) (reveal U G v).2 := by
  unfold outsideRow
  rw [if_neg good]
  let q := ((v c).1,fun i : Outside U => (v c).2 i.val)
  change (label q).elim (Sum.inr c) (fun i => Sum.inl i.val) = _ ↔ ∀ i : Outside U,q.1 < q.2 i
  rw [← ghostIff q ht]
  cases label q <;> simp

theorem markedRow (e : Edge R C) : rowId e = Sum.inr e.2 ↔ e.1 = none := by
  rcases e with ⟨o,c⟩
  cases o <;> simp [rowId]

theorem missing (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
    (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y) : ¬G b := by
  intro hb
  have he := (cloneUsed p hp.1.1 b).mp ((hr (Sum.inr b)).mpr hb)
  exact hp.2 (none,b) he rfl

/-- Conditional on a fixed smaller winner, the increase of the number of
ghost columns is exactly the unseen race label of the selected column. -/
theorem changeCount (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
    (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y) (v : Board R C)
    (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1)
    (ties : ∀ c (r : Outside U),(v c).1 ≠ (v c).2 r.val)
    (hsmall : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p)
    (s : Finset (Edge R C)) (hfull : uniqueBest (family (k+1) univ)
      (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    let B := cutoff U G r₀ p hp.1.1 hr
    let chosen := select U G r₀ (rows p hp.1.1) (fun y => (hr y).mp) B
      (⟨b,missing U G k b p hp hr⟩ : Outside G) (initial U G r₀ k b p hp hr) (info U G v)
    (ghostColumns s).card = (ghostColumns p).card +
      if wins chosen (reveal U G v).2 then 1 else 0 := by
  classical
  let B := cutoff U G r₀ p hp.1.1 hr
  let o := info U G v
  let r := rows p hp.1.1
  let t := initial U G r₀ k b p hp hr
  let result := summary U G r₀ r (fun y => (hr y).mp) B t o
  let fallback : Outside G := ⟨b,missing U G k b p hp hr⟩
  let j := select U G r₀ r (fun y => (hr y).mp) B fallback t o
  have hcap := WastlundGhostObservedBoard.capProperties (oldPrice U G p hp.1.1 hr o)
    (WastlundGhostObservedBoard.out U G r₀ o)
  have nest := physicalNested k univ b _ _ (B o) (hcap b).1 hw hx p s hsmall hfull.1
    (fullBound U G r₀ k b p s hp hr v hfull.1)
  have card : s.card=p.card+1 := by rw [hfull.1.1.2.1,hp.1.2.1]
  obtain ⟨_,e,he,ec,er⟩ := WastlundGhostPhysicalSelector.physical U G r₀ k b p hp hr v hw hx hsmall s hfull
  change result.2 = e.val.2 at ec
  change outsideRow U G r₀ v result.2 = rowId e.val at er
  have hg : ¬G result.2 := by
    intro h
    rw [ec] at h
    have old := (cloneUsed p hp.1.1 e.val.2).mp ((hr _).mpr h)
    exact outsideColumn p s hp.1.1 hfull.1.1.1 nest e he old
  have hj : j.val=result.2 := by change (if h : G result.2 then fallback else ⟨result.2,h⟩).val=_; rw [dif_neg hg]
  have win : wins j (reveal U G v).2 ↔ e.val.1=none := by
    have e' : j=⟨result.2,hg⟩ := Subtype.ext hj
    rw [e',← calledGhost U G r₀ v result.2 hg (ties _),er,ec]
    exact markedRow e.val
  obtain ⟨a,ha,_,ct⟩ := ghostChange p s hp.1.1 hfull.1.1.1 card nest
  obtain ⟨f,_,uniq⟩ := oneNew (by simpa using card) (rows p hp.1.1) (rows s hfull.1.1.1) nest
  have ae : a=e := (uniq a ha).trans (uniq e he).symm
  change (ghostColumns s).card = (ghostColumns p).card + if wins j (reveal U G v).2 then 1 else 0
  simpa only [ae,win] using ct

end WastlundGhostSelectedMark

end

/- Source module: GhostActualWinner -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostActualWinner

open WastlundAdaptiveRace WastlundGhostPhysicalLaw WastlundGhostDeletion WastlundGhostStatistic

variable {R C : Type*} [Fintype R] [Fintype C]

theorem simultaneous (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      ∀ F : Set (Finset (Edge R C)), F.Nonempty →
        ∃ s, uniqueBest F (fun r c => (v c).2 r) (fun c => (v c).1) s := by
  classical
  filter_upwards [actualDistinct (R := R) (C := C) a ha] with v hv
  intro F hF
  let T := Finset.univ.filter (fun s => s∈F)
  have hT : T.Nonempty := by
    obtain ⟨s,hs⟩ := hF
    exact ⟨s,by simp [T,hs]⟩
  obtain ⟨s,hs,hmin⟩ := T.exists_min_image (fun s => ∑ e ∈ s, flatten v e) hT
  have hb : best F (fun r c => (v c).2 r) (fun c => (v c).1) s :=
    ⟨by simpa [T] using hs, fun t ht => hmin t (by simp [T,ht])⟩
  refine ⟨s,hb,?_⟩
  intro t ht
  exact hv t s (le_antisymm (ht.2 s hb.1) (hb.2 t ht.1))

theorem priceInf {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    {s : Finset (Edge R C)} (hs : best F w x s) :
    sInf ((amount w x) '' F) = amount w x s := by
  apply IsLeast.csInf_eq
  refine ⟨⟨s,hs.1,rfl⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hs.2 t ht

theorem recordedCost (a : ℝ) (ha : 0 < a) (z : ℂ) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      ∀ F : Set (Finset (Edge R C)), F.Nonempty →
        ∃ s, uniqueBest F (fun r c => (v c).2 r) (fun c => (v c).1) s ∧
          ∀ d, recorded F (fun r c => (v c).2 r) (fun c => (v c).1) z d =
            if (ghostColumns s).card = d then
              Complex.exp (z*Complex.ofReal (sInf ((amount (fun r c => (v c).2 r) (fun c => (v c).1)) '' F)))
            else 0 := by
  classical
  filter_upwards [simultaneous (R := R) (C := C) a ha] with v hv
  intro F hF
  obtain ⟨s,hs⟩ := hv F hF
  refine ⟨s,hs,?_⟩
  intro d
  split
  · rename_i hd
    rw [priceInf hs.1]
    exact onWinner z hs hd
  · rename_i hd
    apply absent
    rintro ⟨t,ht,hc⟩
    exact hd ((congrArg (fun q => (ghostColumns q).card) (uniqueEq hs ht)).trans hc)

end WastlundGhostActualWinner

end

/- Source module: GhostRaceRegularity -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace WastlundGhostRaceRegularity
open WastlundGhostPhysicalLaw WastlundGhostStatistic WastlundGhostDeletion

variable {R C : Type*} [Fintype R] [Fintype C]

theorem positive (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      (∀ c,0 < (v c).1) ∧ ∀ r c,0 < (v c).2 r := by
  classical
  let rates (e : Option R × C) := e.1.elim a (fun _ => (1:ℝ))
  have hr (e : Option R × C) : 0 < rates e := by
    rcases e with ⟨o,c⟩
    cases o <;> simp [rates,ha]
  letI (e : Option R × C) : IsProbabilityMeasure (expMeasure (rates e)) := isProbabilityMeasure_expMeasure (hr e)
  let μ := Measure.pi (fun e => expMeasure (rates e))
  let A := {x : (Option R × C) → ℝ | ∀ e, 0 < x e}
  have hA : MeasurableSet A := by
    dsimp [A]
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun e => measurableSet_lt measurable_const (measurable_pi_apply e)
  have hm : μ A=1 := by simpa [μ,A] using WastlundExponentialRace.survive rates hr (le_refl (0:ℝ))
  have h : ∀ᵐ x ∂μ, x ∈ A := by
    rw [ae_iff]
    change μ Aᶜ=0
    rw [measure_compl hA (measure_ne_top _ _),hm,measure_univ,tsub_self]
  filter_upwards [(flattenLaw (R:=R) (C:=C) a ha).quasiMeasurePreserving.ae h] with v hv
  exact ⟨fun c => hv (none,c),fun r c => hv (some r,c)⟩

theorem differentClocks (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      ∀ c r, (v c).1 ≠ (v c).2 r := by
  classical
  filter_upwards [actualDistinct (R:=R) (C:=C) a ha] with v hv
  intro c r eq
  have e : (∑ j ∈ ({(none,c)} : Finset (Option R × C)),flatten v j)=
      ∑ j ∈ ({(some r,c)} : Finset (Option R × C)),flatten v j := by
    simpa only [Finset.sum_singleton,flatten,Option.elim_none,Option.elim_some] using eq
  have hs := hv _ _ e
  have e' : ((none,c) : Option R × C)=(some r,c) := Finset.singleton_inj.mp hs
  cases e'

/-- Simultaneous positivity, pairwise physical distinctness, and existence of
a unique winner for every nonempty permitted family on the actual clock law. -/
theorem regular (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      (∀ c,0 ≤ (v c).1) ∧ (∀ r c,0 ≤ (v c).2 r) ∧ (∀ c r,(v c).1 ≠ (v c).2 r) ∧
      ∀ F : Set (Finset (Edge R C)),F.Nonempty →
        ∃ s,uniqueBest F (fun r j => (v j).2 r) (fun j => (v j).1) s := by
  filter_upwards [positive (R:=R) (C:=C) a ha,differentClocks (R:=R) (C:=C) a ha,
    WastlundGhostActualWinner.simultaneous (R:=R) (C:=C) a ha] with v hv hne hu
  exact ⟨fun c => (hv.1 c).le,fun r c => (hv.2 r c).le,hne,hu⟩

end WastlundGhostRaceRegularity

end

/- Source module: GhostFixedRace -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace WastlundGhostFixedRace

open WastlundObservedMatching WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch
open WastlundGhostStatistic WastlundGhostEdge WastlundGhostTemplateObservation
open WastlundGhostObservedCap WastlundGhostClockChoice WastlundGhostBoardRace
open WastlundGhostWeightedRace WastlundAdaptiveRace WastlundGhostPhysicalSelector
open WastlundGhostSelectedMark WastlundGhostMatchingObservation WastlundGhostSmallObservation

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]

variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)
variable (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
variable (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y)

def oldEvent : Set (WastlundGhostObservedBoard.Obs U G) :=
  {o | smallTest (rows p hp.1.1) (survivingCols k univ b p hp)
    (restrict b (data U G r₀ (rows p hp.1.1) (fun y => (hr y).mp)
      (cutoff U G r₀ p hp.1.1 hr) o))}

theorem oldMeasurable : MeasurableSet (oldEvent U G r₀ k b p hp hr) :=
  measurableOldEvent U G r₀ _ _ _ _ _ (measurableCutoff U G r₀ p hp.1.1 hr)

theorem oldIff (v : Board R C) (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1) :
    info U G v ∈ oldEvent U G r₀ k b p hp hr ↔
      best (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p := by
  letI : Nonempty C := ⟨b⟩
  cases isEmpty_or_nonempty (↥p) with
  | inl he =>
    letI := he
    have hk : k=0 := (hp.1.2.1).symm.trans (by simpa only [← Fintype.card_coe] using Fintype.card_eq_zero)
    subst k
    refine ⟨fun _ => emptyOptimal b univ _ _ p hp,fun _ => ?_⟩
    intro _ _ j
    exact isEmptyElim j
  | inr he =>
    letI := he
    exact actualSmall U G r₀ k b p hp hr v hw hx

def factor (z : ℂ) (o : WastlundGhostObservedBoard.Obs U G) : ℂ :=
  (oldEvent U G r₀ k b p hp hr).indicator (fun h =>
    Complex.exp (z*((summary U G r₀ (rows p hp.1.1) (fun y => (hr y).mp)
      (cutoff U G r₀ p hp.1.1 hr) (initial U G r₀ k b p hp hr) h).1:ℂ))) o

theorem factorMeasurable (z : ℂ) : Measurable (factor U G r₀ k b p hp hr z) := by
  have h := measurable_fst.comp (measurableSummary U G r₀ (rows p hp.1.1) (fun y => (hr y).mp)
    (cutoff U G r₀ p hp.1.1 hr) (initial U G r₀ k b p hp hr) (measurableCutoff U G r₀ p hp.1.1 hr))
  exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp h))).indicator
    (oldMeasurable U G r₀ k b p hp hr)

def chosen :=
  select U G r₀ (rows p hp.1.1) (fun y => (hr y).mp) (cutoff U G r₀ p hp.1.1 hr)
    (⟨b,missing U G k b p hp hr⟩ : Outside G) (initial U G r₀ k b p hp hr)

theorem chosenMeasurable : Measurable (chosen U G r₀ k b p hp hr) :=
  measurableSelect U G r₀ _ _ _ _ _ (measurableCutoff U G r₀ p hp.1.1 hr)

def winSet : Set (Board R C) :=
  {v | wins (chosen U G r₀ k b p hp hr (info U G v)) (reveal U G v).2}

theorem winMeasurable : MeasurableSet (winSet U G r₀ k b p hp hr) := by
  let J := chosen U G r₀ k b p hp hr
  have hj : Measurable (fun v => J (info U G v)) :=
    (chosenMeasurable U G r₀ k b p hp hr).comp (measurableInfo U G)
  have he : winSet U G r₀ k b p hp hr =
      ⋃ c : Outside G, {v | J (info U G v)=c} ∩ {v | wins c (reveal U G v).2} := by
    ext v
    simp [winSet,J]
  rw [he]
  exact MeasurableSet.iUnion fun c =>
    ((hj (measurableSet_singleton c)).inter ((measurableWin c).preimage
      (measurable_snd.comp (splitBoard U G (1:ℝ) zero_lt_one).measurable)))

theorem representation (a : ℝ) (ha : 0 < a) (z : ℂ) (large : (family (k+1) (univ : Set C) :
    Set (Finset (Edge R C))).Nonempty) :
    ∀ᵐ v ∂boardLaw C a (fun _ : R => 1),
      raw p (small k univ b) (family (k+1) univ) z v = factor U G r₀ k b p hp hr z (info U G v) ∧
      increment p (small k univ b) (family (k+1) univ) z v =
        (winSet U G r₀ k b p hp hr).indicator
          (fun v => factor U G r₀ k b p hp hr z (info U G v)) v := by
  filter_upwards [WastlundGhostRaceRegularity.regular (R:=R) (C:=C) a ha] with v hv
  obtain ⟨hx,hw,ties,uniq⟩ := hv
  have ih := oldIff U G r₀ k b p hp hr v hw hx
  by_cases h : best (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p
  · obtain ⟨q,hq⟩ := uniq (small k univ b) ⟨p,hp⟩
    have hs : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p := by
      rw [hq.2 p h]
      exact hq
    obtain ⟨s,ht⟩ := uniq (family (k+1) univ) large
    have pe := (WastlundGhostPhysicalSelector.physical U G r₀ k b p hp hr v hw hx hs s ht).1
    have ca := changeCount U G r₀ k b p hp hr v hw hx (fun c i => ties c i.val) hs s ht
    change (ghostColumns s).card = (ghostColumns p).card +
      (if v ∈ winSet U G r₀ k b p hp hr then 1 else 0) at ca
    have hf : factor U G r₀ k b p hp hr z (info U G v)=Complex.exp
        (z*(amount (fun r j => (v j).2 r) (fun j => (v j).1) s:ℂ)) := by
      unfold factor
      rw [Set.indicator_of_mem (ih.mpr h),pe]
    constructor
    · rw [raw,if_pos h,WastlundGhostMixed.fullWinner _ _ _ z s ht,hf]
    · unfold increment
      rw [if_pos h]
      by_cases win : v ∈ winSet U G r₀ k b p hp hr
      · rw [Set.indicator_of_mem win,hf]
        exact onWinner z ht (by simpa only [if_pos win] using ca)
      · rw [Set.indicator_of_notMem win]
        apply absent
        rintro ⟨t,hT,hd⟩
        have cc : (ghostColumns s).card=(ghostColumns p).card := by
          simpa only [if_neg win,Nat.add_zero] using ca
        rw [uniqueEq hT ht,cc] at hd
        omega
  · have hn := fun hm => h (ih.mp hm)
    have hz : factor U G r₀ k b p hp hr z (info U G v)=0 := Set.indicator_of_notMem hn _
    constructor
    · simp [raw,h,hz]
    · by_cases win : v ∈ winSet U G r₀ k b p hp hr <;> simp [increment,h,Set.indicator,win,hz]

include G r₀ hp hr

/-- Positive-rate ghost selection on the actual physical board, conditional
on a proposed small support p. No abstract independence or nesting premise
remains. -/
theorem race (a : ℝ) (ha : 0 < a) (z : ℂ) (large : (family (k+1) (univ : Set C) :
    Set (Finset (Edge R C))).Nonempty) :
    (∫ v, increment p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1)) =
      (a/(a+Fintype.card (Outside U))) •
      ∫ v, raw p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1) := by
  have hrp := representation U G r₀ k b p hp hr a ha z large
  have eq := integral_congr_ae (hrp.mono (fun _ h => h.2))
  rw [eq,integral_indicator (winMeasurable U G r₀ k b p hp hr)]
  unfold winSet
  rw [weighted U G a ha _ (chosenMeasurable U G r₀ k b p hp hr) _
    (factorMeasurable U G r₀ k b p hp hr z)]
  rw [integral_congr_ae (hrp.mono (fun _ h => h.1))]

end WastlundGhostFixedRace

end

/- Source module: GhostPhysicalClockCount -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace WastlundGhostPhysicalRaceFraction
open WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic
open WastlundGhostEdge WastlundGhostOutsideEdge WastlundGhostClockChoice WastlundGhostRowCounts
open WastlundGhostBoardRace WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]

abbrev occupied (p : Finset (Edge R C)) (hp : Legal p) (r : R) : Prop :=
  Sum.inl r ∈ range (rows p hp)

abbrev ghostUsed (p : Finset (Edge R C)) (hp : Legal p) (c : C) : Prop :=
  Sum.inr c ∈ range (rows p hp)

theorem rangeUsed (p : Finset (Edge R C)) (hp : Legal p) (y : R ⊕ C) :
    y ∈ range (rows p hp) ↔ used (occupied p hp) (ghostUsed p hp) y := by
  cases y <;> rfl

theorem clockCount (p : Finset (Edge R C)) (hp : Legal p) (hfit : p.card ≤ Fintype.card R) :
    Fintype.card (Outside (occupied p hp)) = Fintype.card R-p.card+(ghostColumns p).card := by
  classical
  let E : Subtype (ghostUsed p hp) ≃ (↥(ghostColumns p)) :=
    { toFun := fun c => ⟨c.val,by
        have h := (cloneUsed p hp c.val).mp c.property
        simpa [ghostColumns] using h⟩
      invFun := fun c => ⟨c.val,(cloneUsed p hp c.val).mpr (by
        have h := c.property
        simpa [ghostColumns] using h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e := Fintype.card_congr E
  rw [Fintype.card_coe] at e
  have h := outsideCount (rows p hp) (by simpa only [Fintype.card_coe] using hfit)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h.trans (congrArg (fun j => Fintype.card R-p.card+j) e)

end WastlundGhostPhysicalRaceFraction

end

/- Source module: GhostPhysicalRaceFraction -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace WastlundGhostPhysicalRaceFraction
open WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic
open WastlundGhostEdge WastlundGhostOutsideEdge WastlundGhostClockChoice WastlundGhostRowCounts
open WastlundGhostBoardRace WastlundGhostFixedRace WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The exact positive-rate marked physical contribution for an arbitrary
feasible old support. Its rate fraction depends only on the old ghost count. -/
theorem actual (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
    (hfit : k < Fintype.card R) (a : ℝ) (ha : 0 < a) (z : ℂ)
    (large : (family (k+1) (univ : Set C) : Set (Finset (Edge R C))).Nonempty) :
    (∫ v, increment p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1)) =
      (a/(a+((Fintype.card R-k+(ghostColumns p).card:ℕ):ℝ))) •
      ∫ v, raw p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1) := by
  classical
  have hc0 := clockCount p hp.1.1 (hp.1.2.1.le.trans hfit.le)
  have hc := hc0.trans (congrArg (fun q : ℕ => Fintype.card R - q + (ghostColumns p).card) hp.1.2.1)
  have pos : 0 < Fintype.card (Outside (occupied p hp.1.1)) := by omega
  let r₀ := Classical.choice (Fintype.card_pos_iff.mp pos)
  have he := race (occupied p hp.1.1) (ghostUsed p hp.1.1) r₀ k b p hp
    (rangeUsed p hp.1.1) a ha z large
  rw [hc] at he
  exact he

end WastlundGhostPhysicalRaceFraction

end

/- Source module: GhostGroupedRace -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostGroupedRace
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostMixed
open WastlundGhostFixedRace WastlundAdaptiveRace WastlundGhostRacePartition
open WastlundGhostRaceDecomposition WastlundGhostRaceIntegrability
open WastlundGhostActualWinner WastlundGhostRaceRegularity

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]

/-- Grouping by the old count makes the number of competing ordinary clocks
constant and permits exact summation over old supports. -/
theorem group (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (a : ℝ) (ha : 0 < a)
    (fit : k < Fintype.card R)
    (smallNonempty : (small (R:=R) k univ b).Nonempty)
    (largeNonempty : (family (R:=R) (k+1) (univ : Set C)).Nonempty)
    (integ : ∀ d,Integrable (price (family (R:=R) (k+1) (univ : Set C)) z d)
      (boardLaw C a (fun _ : R => 1))) :
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let μ := boardLaw C a (fun _ : R => 1)
    let B := ((Fintype.card R-k+d : ℕ):ℝ)
    (∫ v, incLevel F H z d v ∂μ) = (a/(B+a)) • ∫ v, mixture F H z d v ∂μ := by
  let F := small (R:=R) k univ b
  let H := family (R:=R) (k+1) (univ : Set C)
  let μ := boardLaw C a (fun _ : R => 1)
  let B := ((Fintype.card R-k+d : ℕ):ℝ)
  have hsum : (fun v => ∑ p ∈ level F d,raw p F H z v) =ᵐ[μ] mixture F H z d := by
    filter_upwards [simultaneous (R:=R) (C:=C) a ha] with v hv
    obtain ⟨p,hp⟩ := hv _ smallNonempty
    obtain ⟨s,hs⟩ := hv _ largeNonempty
    exact (sums k b z d v p s hp hs).1
  change (∫ v, ∑ p ∈ level F d, increment p F H z v ∂μ) = (a/(B+a)) • ∫ v, mixture F H z d v ∂μ
  rw [integral_finsetSum _ (fun p _ => incIntegrable μ F H z integ p),
    ← integral_congr_ae hsum, integral_finsetSum _ (fun p _ => rawIntegrable μ F H z integ p),Finset.smul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have h := (Finset.mem_filter.mp hp).2
  have e := WastlundGhostPhysicalRaceFraction.actual k b p h.1 fit a ha z largeNonempty
  simpa only [h.2,add_comm a,B] using e

theorem integrated (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (a : ℝ) (ha : 0 < a)
    (smallNonempty : (small (R:=R) k univ b).Nonempty)
    (largeNonempty : (family (R:=R) (k+1) (univ : Set C)).Nonempty)
    (integ : ∀ d,Integrable (price (family (R:=R) (k+1) (univ : Set C)) z d)
      (boardLaw C a (fun _ : R => 1))) :
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let μ := boardLaw C a (fun _ : R => 1)
    (∫ v,price H z (d+1) v ∂μ) = (∫ v,incLevel F H z d v ∂μ) +
      (∫ v,mixture F H z (d+1) v ∂μ) - ∫ v,incLevel F H z (d+1) v ∂μ := by
  let F := small (R:=R) k univ b
  let H := family (R:=R) (k+1) (univ : Set C)
  let μ := boardLaw C a (fun _ : R => 1)
  have hb : ∀ᵐ v ∂μ, price H z (d+1) v=
      incLevel F H z d v+mixture F H z (d+1) v-incLevel F H z (d+1) v ∧
      (∑ q ∈ level F (d+1),raw q F H z v) = mixture F H z (d+1) v := by
    filter_upwards [regular (R:=R) (C:=C) a ha] with v hv
    obtain ⟨hx,hw,_,hu⟩ := hv
    obtain ⟨p,hp⟩ := hu _ smallNonempty
    obtain ⟨s,hs⟩ := hu _ largeNonempty
    exact ⟨(balance k b z d v hw hx p s hp hs).1,(sums k b z (d+1) v p s hp hs).1⟩
  have hi : ∀ j,Integrable (incLevel F H z j) μ := fun j => levelIntegrable μ F H z integ j
  have hm : Integrable (mixture F H z (d+1)) μ :=
    (integrable_finsetSum _ (fun q _ => rawIntegrable μ F H z integ q)).congr (hb.mono (fun _ h => h.2))
  change (∫ v,price H z (d+1) v ∂μ) = _
  have esub := integral_sub ((hi d).add hm) (hi (d+1))
  have eadd := integral_add (hi d) hm
  exact (integral_congr_ae (hb.mono (fun _ h => h.1))).trans
    (esub.trans (congrArg (fun v : ℂ => v - ∫ x, incLevel F H z (d+1) x ∂μ) eadd))

end WastlundGhostGroupedRace

end

/- Source module: GhostStageRace -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostStageRace
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostMixed
open WastlundGhostFixedRace WastlundGhostRacePartition WastlundGhostRaceDecomposition
open WastlundGhostRaceIntegrability WastlundGhostGroupedRace WastlundGhostBoardStages
open WastlundGhostBoardMatchingLimit WastlundGhostBoardFubini WastlundGhostBoardRegroup
open WastlundGhostCompetitor WastlundGhostActualWinner WastlundGhostRaceRegularity

private theorem subtractChance (h s : ℝ) (hh : 0 < h) (hs : 0 < s) (x : ℂ) :
    x-(h/(s+h)) • x=(s/(s+h)) • x := by
  have he : 1-h/(s+h)=s/(s+h) := by field_simp [(add_pos hs hh).ne']; ring
  rw [← he, sub_smul,one_smul]

private theorem feasible {m c j : ℕ} (hm : j+1 ≤ m) (hc : j ≤ c) (b : Fin (c+1)) :
    (small (R:=Fin m) j univ b).Nonempty ∧
      (family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))).Nonempty := by
  let w (_ : Fin m) (_ : Fin (c+1)) : ℝ := 0
  obtain ⟨p,hp,_⟩ := deletedBase hm hc b w (fun _ _ => le_rfl)
  obtain ⟨s,hs,_⟩ := fullBase hm (Nat.succ_le_succ hc) w
  exact ⟨⟨p,⟨hp.1.1,hp.1.2.1,fun _ _ => mem_univ _⟩,hp.2⟩,
    ⟨s,hs.1,hs.2.1,fun _ _ => mem_univ _⟩⟩

/-- Exact finite positive-rate two-term physical recursion, before taking
the ghost-rate limit. It applies to every ghost count and every feasible
stage, including a square terminal. -/
theorem succ {m c j : ℕ} (hm : j+1 ≤ m) (hc : j ≤ c) (b : Fin (c+1)) (z : ℂ) (d : ℕ)
    (ht : max z.re 0 * ratio (j+1) m (c+1) < 1) {h : ℝ} (hh : 0 < h) :
    let F := small (R:=Fin m) j univ b
    let H := family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))
    let r := ((m-j+d : ℕ):ℝ)
    let s := ((m-j+d+1 : ℕ):ℝ)
    columnExpectation (recordedData H z (d+1)) h =
      (h/(r+h)) • columnExpectation (mixedData F H z d) h+
      (s/(s+h)) • columnExpectation (mixedData F H z (d+1)) h := by
  let F := small (R:=Fin m) j univ b
  let H := family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))
  let μ := columnLaw m (c+1) h
  let r := ((m-j+d : ℕ):ℝ)
  let s := ((m-j+d+1 : ℕ):ℝ)
  have hF := (feasible hm hc b).1
  have hH := (feasible hm hc b).2
  have hi (e) : Integrable (price H z e) μ := actualPrice H z e (ratio_nonnegative _ _ _) ht hh
    (fullCompetitor hm (Nat.succ_le_succ hc) univ)
  have gr (e) := group j b z e h hh (by simpa only [Fintype.card_fin] using (show j < m by omega)) hF hH hi
  have g0 : (∫ v,incLevel F H z d v ∂μ)=(h/(r+h)) • ∫ v,mixture F H z d v ∂μ := by
    simpa only [Fintype.card_fin] using gr d
  have g1 : (∫ v,incLevel F H z (d+1) v ∂μ)=(h/(s+h)) • ∫ v,mixture F H z (d+1) v ∂μ := by
    simpa only [s, Fintype.card_fin, Nat.add_assoc] using gr (d+1)
  have sz : 0 < s := by change 0 < ((m-j+d+1:ℕ):ℝ); positivity
  have eq := integrated j b z d h hh hF hH hi
  change (∫ v,price H z (d+1) v ∂μ)=_ at eq
  rw [g0,g1,add_sub_assoc,subtractChance h s hh sz] at eq
  exact eq

/-- The zero-ghost row receives contributions only from a zero-ghost old
winner whose newly selected clock is ordinary. -/
theorem zero {m c j : ℕ} (hm : j+1 ≤ m) (hc : j ≤ c) (b : Fin (c+1)) (z : ℂ)
    (ht : max z.re 0 * ratio (j+1) m (c+1) < 1) {h : ℝ} (hh : 0 < h) :
    let F := small (R:=Fin m) j univ b
    let H := family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))
    let r := ((m-j : ℕ):ℝ)
    columnExpectation (recordedData H z 0) h =
      (r/(r+h)) • columnExpectation (mixedData F H z 0) h := by
  let F := small (R:=Fin m) j univ b
  let H := family (R:=Fin m) (j+1) (univ : Set (Fin (c+1)))
  let μ := columnLaw m (c+1) h
  let r := ((m-j : ℕ):ℝ)
  have hF := (feasible hm hc b).1
  have hH := (feasible hm hc b).2
  have hi (e) : Integrable (price H z e) μ := actualPrice H z e (ratio_nonnegative _ _ _) ht hh
    (fullCompetitor hm (Nat.succ_le_succ hc) univ)
  have gr := group j b z 0 h hh (by simpa only [Fintype.card_fin] using (show j < m by omega)) hF hH hi
  have g0 : (∫ v,incLevel F H z 0 v ∂μ)=(h/(r+h)) • ∫ v,mixture F H z 0 v ∂μ := by
    simpa only [Fintype.card_fin,Nat.add_zero] using gr
  have reg := regular (R:=Fin m) (C:=Fin (c+1)) h hh
  have hb : ∀ᵐ v ∂μ, price H z 0 v = mixture F H z 0 v-incLevel F H z 0 v ∧
      (∑ q ∈ level F 0,raw q F H z v)=mixture F H z 0 v := by
    filter_upwards [reg] with v hv
    obtain ⟨hx,hw,_,hu⟩ := hv
    obtain ⟨p,hp⟩ := hu _ hF
    obtain ⟨s,hs⟩ := hu _ hH
    exact ⟨(balance j b z 0 v hw hx p s hp hs).2,(sums j b z 0 v p s hp hs).1⟩
  have hmixed : Integrable (mixture F H z 0) μ :=
    (integrable_finsetSum _ (fun p _ => rawIntegrable μ F H z hi p)).congr (hb.mono (fun _ hp => hp.2))
  have rz : 0 < r := by change 0 < ((m-j:ℕ):ℝ); exact_mod_cast (show 0 < m-j by omega)
  change (∫ v,price H z 0 v ∂μ)=_
  rw [integral_congr_ae (hb.mono (fun _ hp => hp.1)),integral_sub hmixed
    (levelIntegrable μ F H z hi 0),g0,subtractChance h r hh rz] <;> rfl

end WastlundGhostStageRace

end

/- Source module: GhostH1Result -/
noncomputable section
namespace WastlundGhostH1Result

/-- The physical random-assignment integral satisfies the cleared
triangular recurrence, for every feasible rectangular board and throughout
the proposed open disk. No finite-rate or limit hypothesis is assumed. -/
theorem result : WastlundGhostH1Assembly.H1 := by
  apply WastlundGhostH1Assembly.fromRates
  intro k m n hk hm hn z hz j d hj hd h hh
  exact WastlundGhostStageRace.succ (hj.trans hm)
    (show j ≤ n-k+j by omega) (⟨0,Nat.zero_lt_succ _⟩ : Fin (n-k+j+1)) z d
    (WastlundGhostBoardStages.stageTilt hj hm hn z hz) hh

end WastlundGhostH1Result

end

namespace WastlundH1CatalogPreflight
open scoped BigOperators
open MeasureTheory

abbrev Costs (m n : ℕ) := Fin m → Fin n → ℝ

noncomputable def minCost {m n : ℕ} (k : ℕ) (a : Costs m n) : ℝ :=
  sInf {v | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
    v = ∑ i, a (row i) (col i)}

noncomputable def momentGF (k m n : ℕ) (z : ℂ) : ℂ :=
  ∫ a : Costs m n in {a | ∀ i j, 0 ≤ a i j},
    Complex.exp (z * (minCost k a : ℂ) - ((∑ i, ∑ j, a i j : ℝ) : ℂ))

/-- Definitional comparison with the independent literal catalog formulas. -/
theorem physical_eq_catalog (k m n : ℕ) (z : ℂ) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n z = momentGF k m n z := rfl
end WastlundH1CatalogPreflight

namespace OMA
open WastlundH1CatalogPreflight
theorem solution :
∀ k m n : ℕ, 2 ≤ k → k ≤ m → k ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∃ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) ∧
        L k k = momentGF k m n z := WastlundGhostH1Result.result
end OMA
