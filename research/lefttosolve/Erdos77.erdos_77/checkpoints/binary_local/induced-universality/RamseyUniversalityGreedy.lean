prelude
import RamseyUniversalitySparse
import RamseyUniversalityBuckets

namespace Erdos77Universality

/-- Buckets of distinct vertices, mutually disjoint, remaining inside T. -/
structure Parts {V : Type} {n : Nat} (P : Fin n → List V) (T : List V) : Prop where
  nodup : ∀ i, (P i).Nodup
  inside : ∀ i, P i⊆T
  separate : ∀ i j, i≠j → ∀ x∈P i, ∀ y∈P j, x≠y

/-- An induced copy with vertex i in the i-th requested bucket. The upper
triangle specifies all edges and nonedges for a symmetric graph. -/
def InBuckets {V : Type} {n : Nat} (R : V → V → Bool) (H : Fin n → Fin n → Bool)
    (P : Fin n → List V) : Prop :=
  ∃ e : Fin n → V, (∀ i, e i∈P i) ∧ ∀ i j, i.val<j.val → R (e i) (e j)=H i j

private theorem opposite_test (a b : Bool) : (!(a == !b))=(a == b) := by
  cases a <;> cases b <;> rfl

/-- Either embed an arbitrary template with exact colors on every upper-triangular
pair, or produce a split usable against every chosen monochromatic k-list. -/
theorem embed_or_fork {V : Type} (R : V → V → Bool) (k C m : Nat)
    (Cpos : 0<C) (slack : k+1≤C) (mpos : 0<m) (n : Nat)
    (H : Fin n → Fin n → Bool) (P : Fin n → List V) (T : List V)
    (parts : Parts P T) (width : n≤C) (size : ∀ i, C^n*m≤(P i).length) :
    InBuckets R H P ∨ Fork R k m T := by
  induction n with
  | zero => exact Or.inl ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    let t := C^n*m
    let Q (v : V) (j : Fin n) := (P j.succ).filter (fun y => R v y == H 0 j.succ)
    have tpos : 0<t := Nat.mul_pos (Nat.pow_pos Cpos) mpos
    have mt : m≤t := by
      have nz : 1≤C^n := Nat.pow_pos Cpos
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right m nz
    have sz (j : Fin (n+1)) : C*t≤(P j).length := by
      simpa only [t,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using size j
    by_cases good : ∃ v∈P 0, ∀ j, t≤(Q v j).length
    · obtain ⟨v,hv,keep⟩ := good
      have nextParts : Parts (Q v) T := by
        refine ⟨fun j => (List.filter_sublist.nodup (parts.nodup j.succ)),?_,?_⟩
        · intro j x hx
          exact parts.inside j.succ (List.mem_filter.mp hx).1
        · intro i j hij x hx y hy
          exact parts.separate i.succ j.succ (fun e => hij (Fin.succ_inj.mp e)) x
            (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
      rcases ih (fun i j => H i.succ j.succ) (Q v) nextParts (by omega) keep with emb|fork
      · obtain ⟨e,mem,col⟩ := emb
        let f : Fin (n+1) → V := Fin.cases v e
        refine Or.inl ⟨f,?_,?_⟩
        · intro i
          refine Fin.cases hv (fun j => (List.mem_filter.mp (mem j)).1) i
        · intro i j
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => intro h; exact False.elim (Nat.lt_irrefl _ h)
            | succ j => intro _; exact beq_iff_eq.mp (List.mem_filter.mp (mem j)).2
          | succ i =>
            induction j using Fin.cases with
            | zero => intro h; exact False.elim (Nat.not_lt_zero _ h)
            | succ j => intro h; exact col i j (Nat.lt_of_succ_lt_succ h)
      · exact Or.inr fork
    · let p (j : Fin n) (v : V) : Bool := decide ((Q v j).length<t)
      have cover : ∀ x∈P 0, ∃ j, p j x=true := by
        intro x hx
        have neg : ¬∀ j, t≤(Q x j).length := fun h => good ⟨x,hx,h⟩
        obtain ⟨j,deficit⟩ := Classical.not_forall.mp neg
        exact ⟨j,decide_eq_true (Nat.lt_of_not_ge deficit)⟩
      have wide : n*m≤C*t := Nat.mul_le_mul (by omega) mt
      obtain ⟨j,dense⟩ := large_bucket n p (P 0) m
        (Nat.lt_of_lt_of_le (Nat.mul_pos Cpos tpos) (sz 0)) (Nat.le_trans wide (sz 0)) cover
      let A := (P 0).filter (p j)
      have asub : A.Sublist (P 0) := List.filter_sublist
      have between : m+k*t≤C*t := by
        have h := Nat.mul_le_mul_right t slack
        rw [Nat.succ_mul] at h
        omega
      refine Or.inr (fork_of_sparse R (!(H 0 j.succ)) T A (P j.succ) k m t
        (asub.nodup (parts.nodup 0)) (parts.nodup _) (fun _ hx => parts.inside 0 (asub.subset hx))
        (parts.inside _) (fun x hx y hy => parts.separate 0 j.succ (Ne.symm (Fin.succ_ne_zero _))
          x (asub.subset hx) y hy) dense (Nat.le_trans between (sz _)) ?_)
      intro x hx
      have hb : (Q x j).length<t := of_decide_eq_true (List.mem_filter.mp hx).2
      simpa only [opposite_test] using Nat.le_of_lt hb

end Erdos77Universality
#print axioms Erdos77Universality.embed_or_fork
