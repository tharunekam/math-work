import GhostSwitch
import GhostStatistic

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
