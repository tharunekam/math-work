module
public import RamseyBooleanRectangles
public import RamseyHereditaryEdits

public section

namespace Erdos77BinaryDiagonal

/-- Every binary principal restriction of M has a diagonal cover by L
monochromatic rectangles. This is the combinatorial datum supplied by a
deterministic communication protocol for an exact Boolean table. -/
def CoversBooleanRestrictions {V K : Type} [Field K] (M : Matrix V V K) (L : ℕ) : Prop :=
  ∀ T : Finset V, (∀ x y : T, M x y=0 ∨ M x y=1) →
    ∃ A B : Fin L → Finset T, ∃ shade : Fin L → Bool,
      (∀ x : T,∃ i,x∈A i ∧ x∈B i) ∧
      ∀ i x∈A i, ∀ y∈B i,M x y=if shade i then 1 else 0

/-- Applies a supplied full Boolean cover to the exact fit on a principal
subset and absorbs every non-Boolean diagonal through its rank bound. -/
theorem clean_subset_rectangle_bound {V K : Type} [Fintype V] [Field K]
    {k L : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix V V K) (covers : CoversBooleanRestrictions M L) (T : Finset V)
    (fit : ∀ x∈T, ∀ y∈T,x≠y → M x y=if G.Adj x y then 1 else 0) :
    T.card≤M.rank*(M.rank+1)+L*(k-1) := by
  classical
  let bad (x : V) := M x x≠0 ∧ M x x≠1
  let U := T.filter (fun x => ¬bad x)
  let Q := M.submatrix (fun x : T => (x:V)) (fun x : T => (x:V))
  have Qcap : Q.rank≤M.rank := Matrix.rank_submatrix_le _ _ _
  have exc := exceptional_diagonal Q (fun x y ne => by
    change M x y=0 ∨ M x y=1
    rw [fit x x.property y y.property (fun e => ne (Subtype.ext e))]
    by_cases h : G.Adj (x:V) (y:V) <;> simp [h])
  let incl : T ↪ V := Function.Embedding.subtype _
  have eq : (Finset.univ.filter (fun x : T => bad x)).map incl=T.filter bad := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨y.property,(Finset.mem_filter.mp hy).2⟩
    · intro h
      obtain ⟨ht,hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_map.mpr ⟨⟨x,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,rfl⟩
  have exc' : (T.filter bad).card≤M.rank*(M.rank+1) := by
    rw [←eq,Finset.card_map,←Fintype.card_subtype]
    exact exc.trans (Nat.mul_le_mul Qcap (Nat.add_le_add_right Qcap 1))
  have bits (x y : U) : M x y=0 ∨ M x y=1 := by
    by_cases e : x=y
    · subst y
      have h := (Finset.mem_filter.mp x.property).2
      by_cases z : M x x=0
      · exact Or.inl z
      · exact Or.inr (Classical.not_not.mp (fun o => h ⟨z,o⟩))
    · rw [fit x (Finset.mem_filter.mp x.property).1 y (Finset.mem_filter.mp y.property).1
          (fun v => e (Subtype.ext v))]
      by_cases a : G.Adj (x:V) (y:V) <;> simp [a]
  obtain ⟨A,B,shade,coversdiag,monochrome⟩ := covers U bits
  let emb : U ↪ V := Function.Embedding.subtype _
  have bound := rectangle_trace_bound G red blue U (fun i => (A i).map emb) (fun i => (B i).map emb) shade
    (fun x hx => by
      obtain ⟨i,ha,hb⟩ := coversdiag ⟨x,hx⟩
      exact ⟨i,Finset.mem_map.mpr ⟨_,ha,rfl⟩,Finset.mem_map.mpr ⟨_,hb,rfl⟩⟩)
    (fun i x hx y hy ne => by
      obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
      have a := fit x' (Finset.mem_filter.mp x'.property).1 y' (Finset.mem_filter.mp y'.property).1 ne
      have b := a.symm.trans (monochrome i x' hx' y' hy')
      change G.Adj (x':V) (y':V) ↔ shade i=true
      cases c : shade i <;> by_cases e : G.Adj (x':V) (y':V) <;> simp [c,e] at b ⊢)
  rw [Fintype.card_fin] at bound
  have split := Finset.card_filter_add_card_filter_not (s := T) bad
  change (T.filter bad).card+U.card=T.card at split
  omega

/-- Errors in either orientation are counted once per unordered pair.
Every hereditary Boolean rectangular cover yields this exact edit bound. -/
theorem rectangle_edit_bound {V K : Type} [Fintype V] [Field K]
    {k L : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix V V K) (covers : CoversBooleanRestrictions M L) :
    (Fintype.card V)^2 ≤ (M.rank*(M.rank+1)+L*(k-1))*
      (2*Erdos77FactorRigidity.errorCount (fun x y => decide (G.Adj x y)) (fun x y => M x y)
        Finset.univ.toList+Fintype.card V) := by
  classical
  let S := (Finset.univ : Finset V).toList
  have h := Erdos77FactorRigidity.hereditary_edit_bound (fun x y => decide (G.Adj x y))
    (fun x y => M x y) S (M.rank*(M.rank+1)+L*(k-1)) (fun T _ uniq fit => by
      rw [←List.toFinset_card_of_nodup uniq]
      exact clean_subset_rectangle_bound G red blue M covers T.toFinset (fun x hx y hy ne =>
        by simpa only [decide_eq_true_eq] using fit x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) ne))
  simpa only [S,Finset.length_toList,Finset.card_univ] using h

end Erdos77BinaryDiagonal

#print axioms Erdos77BinaryDiagonal.clean_subset_rectangle_bound
#print axioms Erdos77BinaryDiagonal.rectangle_edit_bound
