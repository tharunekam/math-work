import FleetHelpers.OrdinaryArcRepair
import Mathlib.Tactic

namespace FleetHelpers.AugmentableHoleBarrier
open Finset FleetHelpers.UniformForks FleetHelpers.OrdinaryArcRepair
variable {V : Type*} [Fintype V] [DecidableEq V]

def row (A : Finset (V×V)) (i : V) : Finset V := out (direction A) i
def forkCount (A : Finset (V×V)) : ℕ := ∑ i,((row A i).card).choose 2
def holes (H : Finset (Finset V)) (A : Finset (V×V)) : ℤ :=
  (((Fintype.card V).choose 3 : ℕ) : ℤ)-(H.card : ℤ)-(forkCount A : ℤ)

private theorem insert_rows (A : Finset (V×V)) (i j k : V) :
    row (insert (i,j) A) k = if k=i then insert j (row A k) else row A k := by
  by_cases h : k=i
  · subst k
    ext t
    simp [row,out,direction]
  · ext t
    simp [row,out,direction,h]

theorem insert_forks (A : Finset (V×V)) (i j : V) (newArc : (i,j)∉A) :
    forkCount (insert (i,j) A)=forkCount A+(row A i).card := by
  classical
  have fresh : j∉row A i := by simpa [row,out,direction] using newArc
  have term (k : V) : ((row (insert (i,j) A) k).card).choose 2 =
      ((row A k).card).choose 2+(if k=i then (row A i).card else 0) := by
    rw [insert_rows]
    by_cases eq : k=i
    · subst k
      rw [if_pos rfl,if_pos rfl,card_insert_of_notMem fresh]
      simp [Nat.choose_succ_succ,Nat.add_comm]
    · simp [eq]
  simp [forkCount,term,sum_add_distrib]

/-- If a one-edge augmentation has a q bound on every admissible outgoing
row and at least m holes, its predecessor already has at least m+1−q holes.
The subtraction uses integers so the inequality also covers small m. -/
theorem transfer (H : Finset (Finset V)) (A : Finset (V×V)) (s : Finset V) (missing : s∉H)
    (orient : Oriented A) (valid : Valid H A) (q : ℕ) (m : ℤ)
    (augmented : ∀ B⊆A,Oriented B → Valid (insert s H) B →
      (∀ i,(row B i).card≤q) ∧ m≤holes (insert s H) B) :
    m+1-(q:ℤ) ≤ holes H A := by
  classical
  obtain ⟨B,ba,ob,vb,close⟩ := one H A orient valid s
  obtain ⟨cap,minimum⟩ := augmented B ba ob vb
  have count : forkCount A≤forkCount B+q := by
    by_cases be : B=A
    · subst B
      omega
    · have lt := card_lt_card (ssubset_of_subset_of_ne ba be)
      have oneDiff : (A\B).card=1 := by rw [card_sdiff_of_subset ba]; omega
      obtain ⟨p,ident⟩ := card_eq_one.mp oneDiff
      have hp : p∈A\B := by rw [ident]; simp
      have fresh := (mem_sdiff.mp hp).2
      have eq : A=insert p B := by
        ext y
        constructor
        · intro hy
          by_cases hb : y∈B
          · exact mem_insert_of_mem hb
          · have hd : y∈A\B := mem_sdiff.mpr ⟨hy,hb⟩
            rw [ident,mem_singleton] at hd
            exact mem_insert.mpr (Or.inl hd)
        · intro hy
          rcases mem_insert.mp hy with same|old
          · simpa only [same] using (mem_sdiff.mp hp).1
          · exact ba old
      obtain ⟨i,j⟩ := p
      rw [eq,insert_forks B i j fresh]
      exact Nat.add_le_add_left (cap i) _
  unfold holes at minimum ⊢
  rw [card_insert_of_notMem missing] at minimum
  push_cast at minimum
  omega

theorem fifteen (H : Finset (Finset (Fin 15))) (A : Finset ((Fin 15)×(Fin 15)))
    (s : Finset (Fin 15)) (missing : s∉H) (orient : Oriented A) (valid : Valid H A)
    (augmented : ∀ B⊆A,Oriented B → Valid (insert s H) B →
      (∀ i,(row B i).card≤6) ∧ 27≤holes (insert s H) B) : 22≤holes H A := by
  have h := transfer H A s missing orient valid 6 27 augmented
  norm_num at h
  exact h

/-- A partition of each ordinary link into q cliques bounds the cardinal
of every admissible oriented row by q. The colouring of the source itself
is arbitrary, since an oriented row cannot contain its own source. -/
theorem cap_from_link_coloring (H : Finset (Finset V)) (A : Finset (V×V))
    (orient : Oriented A) (valid : Valid H A) (q : ℕ) (color : V→V→Fin q)
    (cliques : ∀ i j k : V,i≠j → i≠k → j≠k → color i j=color i k →
      ({i,j,k}:Finset V)∈H) (i : V) : (row A i).card≤q := by
  classical
  have inj : Set.InjOn (color i) (row A i : Set V) := by
    intro j hj k hk eq
    by_contra ne
    have js : (i,j)∈A := of_decide_eq_true (mem_filter.mp hj).2
    have ks : (i,k)∈A := of_decide_eq_true (mem_filter.mp hk).2
    have ij : i≠j := by
      intro h
      have loop : (i,i)∈A := by simpa only [←h] using js
      exact orient i i loop loop
    have ik : i≠k := by
      intro h
      have loop : (i,i)∈A := by simpa only [←h] using ks
      exact orient i i loop loop
    have sub : ({j,k}:Finset V) ⊆ out (direction A) i := by
      intro z hz
      rcases mem_insert.mp hz with h|h
      · simpa only [h] using hj
      · have ze := mem_singleton.mp h
        simpa only [ze] using hk
    have fork : (⟨i,{j,k}⟩ : Σ _ : V,Finset V) ∈ forks (direction A) :=
      mem_sigma.mpr ⟨mem_univ _,mem_powersetCard.mpr ⟨sub,by simp [ne]⟩⟩
    exact valid _ fork (cliques i j k ij ik ne eq)
  have b := card_le_card (subset_univ ((row A i).image (color i)))
  rw [card_image_of_injOn inj] at b
  simpa only [card_univ,Fintype.card_fin] using b

theorem fifteen_colored (H : Finset (Finset (Fin 15))) (A : Finset ((Fin 15)×(Fin 15)))
    (s : Finset (Fin 15)) (missing : s∉H) (orient : Oriented A) (valid : Valid H A)
    (color : Fin 15→Fin 15→Fin 6)
    (cliques : ∀ i j k,i≠j → i≠k → j≠k → color i j=color i k →
      ({i,j,k}:Finset (Fin 15))∈insert s H)
    (minimum : ∀ B⊆A,Oriented B → Valid (insert s H) B → 27≤holes (insert s H) B) :
    22≤holes H A := by
  apply fifteen H A s missing orient valid
  intro B inc o v
  exact ⟨cap_from_link_coloring (insert s H) B o v 6 color cliques,minimum B inc o v⟩

end FleetHelpers.AugmentableHoleBarrier
