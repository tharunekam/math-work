import GhostPhysical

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
