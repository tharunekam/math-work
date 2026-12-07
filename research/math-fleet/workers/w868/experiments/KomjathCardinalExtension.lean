import W868Draft.KomjathVertexRamsey

set_option autoImplicit false
set_option warningAsError true

namespace W868.KomjathClique
open W868.CofinalBlocks

universe u v w

/-- Change the ambient order while retaining all entries of the finite row. -/
def mapRow {A : Type u} {C : Type v} [LinearOrder A] [LinearOrder C] {t : ℕ}
    (e : A ↪o C) (x : FiniteRow t A) : FiniteRow t C :=
  ⟨fun i => e (x.val i), e.strictMono.comp x.property⟩

private theorem mapRow_injective {A : Type u} {C : Type v} [LinearOrder A] [LinearOrder C]
    {t : ℕ} (e : A ↪o C) : Function.Injective (mapRow (t := t) e) := by
  intro x y eq
  apply Subtype.ext
  funext i
  exact e.injective (congrArg (fun z : FiniteRow t C => z.val i) eq)

theorem transfer_role_copy {A : Type u} {C : Type v} [LinearOrder A] [LinearOrder C]
    {K : Type w} {n t B : ℕ} {G : SimpleGraph (Fin n)} (e : A ↪o C)
    {paint : FiniteRow t C → K} (h : HomogeneousRoleCopy G B (fun r => paint (mapRow e r))) :
    HomogeneousRoleCopy G B paint := by
  obtain ⟨k, rows, inj, colour, edge, roles⟩ := h
  let moved (i : Fin n) := mapRow e (rows i)
  have movedInj : Function.Injective moved := (mapRow_injective e).comp inj
  have comp (i j : Fin n) (a b : ℕ) :
      entry (moved i) a < entry (moved j) b ↔ entry (rows i) a < entry (rows j) b :=
    e.lt_iff_lt
  have rel (i j : Fin n) (d : ℕ) : Interlaces (t+1) d (entry (moved i)) (entry (moved j)) ↔
      Interlaces (t+1) d (entry (rows i)) (entry (rows j)) :=
    interlaces_of_comparisons (comp i j) (comp j i)
  have fw (i j : Fin n) : Forward G Fin.valEmbedding B (moved i) (moved j) ↔
      Forward G Fin.valEmbedding B (rows i) (rows j) := by
    constructor
    · rintro ⟨d,a,b,ab,value,r⟩
      exact ⟨d,a,b,ab,value,(rel i j d).mp r⟩
    · rintro ⟨d,a,b,ab,value,r⟩
      exact ⟨d,a,b,ab,value,(rel i j d).mpr r⟩
  refine ⟨k,moved,movedInj,colour,?_,fun i j d => (rel i j d).trans (roles i j d)⟩
  intro i j
  rw [← edge i j]
  change (moved i ≠ moved j ∧ _) ↔ (rows i ≠ rows j ∧ _)
  exact and_congr (not_congr (movedInj.eq_iff.trans inj.eq_iff.symm))
    (or_congr (fw i j) (fw j i))

private noncomputable def startingRow {A : Type u} [LinearOrder A] [NoMaxOrder A]
    (t : ℕ) (a : A) : FiniteRow t A := by
  classical
  let f (i : ℕ) : A := Nat.rec (motive := fun _ => A) a (fun _ y => (exists_gt y).choose) i
  have rising : StrictMono f := strictMono_nat_of_lt_succ (fun i => (exists_gt (f i)).choose_spec)
  exact ⟨fun i => f i.val, fun _ _ lt => rising lt⟩

/-- The finite-row vertex type has exactly the original infinite cardinality. -/
theorem finiteRow_cardinal {A : Type u} [LinearOrder A] [NoMaxOrder A] (t : ℕ)
    (inf : Cardinal.aleph0 ≤ Cardinal.mk A) : Cardinal.mk (FiniteRow t A) = Cardinal.mk A := by
  apply le_antisymm
  · have upper : Cardinal.mk (FiniteRow t A) ≤ Cardinal.mk (Fin (t+1) → A) :=
      Cardinal.mk_le_of_injective (f := Subtype.val) Subtype.val_injective
    refine upper.trans ?_
    simpa only [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.lift_mk_fin,
      Cardinal.power_natCast] using (Cardinal.power_nat_le (n := t+1) inf)
  · apply Cardinal.mk_le_of_injective (f := startingRow (A := A) t)
    intro x y eq
    have atZero := congrArg (fun z : FiniteRow t A => z.val 0) eq
    change x = y at atZero
    exact atZero

/-- At every infinite cardinal, including singular cardinals, every smaller palette
gives a monochromatic induced copy preserving all pair roles. -/
theorem vertex_ramsey_all_infinite {K : Type u} (hostCard : Cardinal.{u})
    (infiniteHost : Cardinal.aleph0 ≤ hostCard) (small : Cardinal.mk K < hostCard)
    {n t B M : ℕ} (G : SimpleGraph (Fin n)) (base : 4 ≤ B)
    (upper : ∀ i : Fin n, weight B i.val ≤ M) (long : 2*M ≤ t+1)
    (paint : FiniteRow t hostCard.ord.ToType → K) :
    Cardinal.mk (FiniteRow t hostCard.ord.ToType) = hostCard ∧ HomogeneousRoleCopy G B paint := by
  classical
  let _ : NoMaxOrder hostCard.ord.ToType := Cardinal.noMaxOrder infiniteHost
  have cardHost : Cardinal.mk hostCard.ord.ToType = hostCard := by simp
  let _ : Nonempty hostCard.ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp ((Cardinal.aleph0_pos.trans_le (infiniteHost.trans_eq cardHost.symm)).ne')
  let _ : Nonempty K := ⟨paint (startingRow t (Classical.choice (inferInstance : Nonempty hostCard.ord.ToType)))⟩
  refine ⟨(finiteRow_cardinal t (infiniteHost.trans_eq cardHost.symm)).trans cardHost, ?_⟩
  have through (μ : Cardinal.{u}) (reg : μ.IsRegular) (fit : μ ≤ hostCard)
      (palette : Cardinal.mk K < μ) : HomogeneousRoleCopy G B paint := by
    have hcof : Order.cof μ.ord.ToType = μ := by
      rw [Ordinal.cof_toType]
      exact le_antisymm (Ordinal.cof_ord_le _) reg.le_cof_ord
    let _ : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder reg.aleph0_le
    let _ : Nonempty μ.ord.ToType := Cardinal.mk_ne_zero_iff.mp (by
      simpa only [Cardinal.mk_toType, Cardinal.card_ord] using (Cardinal.aleph0_pos.trans_le reg.aleph0_le).ne')
    have ordered : Ordinal.type ((· < ·) : μ.ord.ToType → μ.ord.ToType → Prop) ≤
        Ordinal.type ((· < ·) : hostCard.ord.ToType → hostCard.ord.ToType → Prop) := by
      simpa only [Ordinal.type_toType] using (Cardinal.ord_le_ord.mpr fit)
    let e := (Ordinal.type_le_iff.mp ordered).some.toOrderEmbedding
    apply transfer_role_copy e
    exact vertex_ramsey_at (bounded_small (palette.trans_eq hcof.symm)) G base upper long _
  by_cases inf : Cardinal.aleph0 ≤ Cardinal.mk K
  · exact through _ (Cardinal.isRegular_succ inf) (Order.succ_le_of_lt small) (Order.lt_succ _)
  · exact through _ Cardinal.isRegular_aleph0 infiniteHost (lt_of_not_ge inf)

/-- A nonempty finite graph has a vertex-Ramsey extension of every infinite
cardinality, with exactly the same finite clique sizes. -/
theorem exists_clique_preserving_vertex_ramsey {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hostCard : Cardinal.{u}) (inf : Cardinal.aleph0 ≤ hostCard) :
    ∃ (V : Type u) (H : SimpleGraph V), Cardinal.mk V = hostCard ∧
      (∀ (K : Type u), Cardinal.mk K < hostCard → ∀ paint : V → K,
        ∃ k : K, ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, paint (f i) = k) ∧
          ∀ i j, H.Adj (f i) (f j) ↔ G.Adj i j) ∧
      ∀ r : ℕ, (∃ f : Fin r → V, CompleteMap H f) ↔
        ∃ f : Fin r → Fin n, CompleteMap G f := by
  let M := weight 4 n
  let t := 2*M
  let V := FiniteRow t hostCard.ord.ToType
  let H : SimpleGraph V := tupleGraph G Fin.valEmbedding 4 t
  have upper (i : Fin n) : weight 4 i.val ≤ M := by
    exact (Nat.pow_lt_pow_right (by decide : 1 < 4) (Nat.succ_lt_succ i.isLt)).le
  have long : 2*M ≤ t+1 := Nat.le_succ _
  have oneSmall : Cardinal.mk (ULift.{u} Unit) < hostCard := by
    simpa using Cardinal.one_lt_aleph0.trans_le inf
  obtain ⟨size, _, cover, _, _, agrees, _⟩ := vertex_ramsey_all_infinite hostCard inf oneSmall
    G (by decide : 4 ≤ 4) upper long (fun _ => (ULift.up () : ULift.{u} Unit))
  refine ⟨V,H,size,?_,?_⟩
  · intro K small paint
    obtain ⟨_, k, f, inj, col, adj, _⟩ := vertex_ramsey_all_infinite hostCard inf small
      G (by decide : 4 ≤ 4) upper long paint
    exact ⟨k, f, inj, col, adj⟩
  · intro r
    constructor
    · rintro ⟨f,hf⟩
      cases r with
      | zero => exact ⟨fun _ => ⟨0,hn⟩, fun i => Fin.elim0 i⟩
      | succ r =>
        cases r with
        | zero => exact ⟨fun _ => ⟨0,hn⟩, fun i j h => (h (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))).elim⟩
        | succ r =>
          obtain ⟨g, _, hg⟩ := finite_graph_reflection G Fin.valEmbedding (by decide : 4 ≤ 4)
            upper long f hf
          exact ⟨g,hg⟩
    · rintro ⟨g,hg⟩
      exact ⟨fun i => cover (g i), fun i j h => (agrees _ _).mpr (hg _ _ h)⟩

#print axioms exists_clique_preserving_vertex_ramsey
#print axioms transfer_role_copy
#print axioms finiteRow_cardinal
#print axioms vertex_ramsey_all_infinite

end W868.KomjathClique
