import DefectOneQuotient

namespace W68DefectOneQuotient

/-- An integer congruent to one modulo k cannot have square divisible by k>1. -/
theorem square_residue_one (k b m t : ℤ) (hk : 1 < k) (modulus : m=k*b+1)
    (mult : m^2=k*t^2) : False := by
  rw [modulus] at mult
  have factor : k*(t^2-k*b^2-2*b)=1 := by nlinarith only [mult]
  have cofactor : 1 ≤ t^2-k*b^2-2*b := by
    by_contra! h
    have hz := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ k)
      (by omega : t^2-k*b^2-2*b ≤ 0)
    omega
  have bound := mul_le_mul_of_nonneg_left cofactor (by omega : 0 ≤ k)
  nlinarith only [bound, factor, hk]

/-- A real signed adjacency block of dimension m, with square kI and trace
−m, forces m²=k t² for an integer t. -/
theorem signed_square_trace {V : Type*} [Fintype V] [DecidableEq V]
    (S : Matrix V V ℝ) (k : ℕ) (hk : 0 < k)
    (square : S*S=(k:ℝ) • (1 : Matrix V V ℝ))
    (trace : S.trace= -(Fintype.card V : ℝ)) :
    ∃ t : ℤ, (Fintype.card V : ℤ)^2=(k:ℤ)*t^2 := by
  let d := Real.sqrt (k:ℝ)
  have hd : 0<d := Real.sqrt_pos.2 (by exact_mod_cast hk)
  have dd : d^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  let T := d⁻¹ • S
  have invol : T*T=1 := by
    dsimp only [T]
    rw [smul_mul_assoc, mul_smul_comm, square, smul_smul, smul_smul]
    have scalar : d⁻¹*d⁻¹*(k:ℝ)=1 := by rw [← dd]; field_simp [hd.ne']
    first | rw [scalar, one_smul] | rw [← mul_assoc, scalar, one_smul]
  obtain ⟨r, tr⟩ := involution_trace T invol
  simp only [T, Matrix.trace_smul, trace, smul_eq_mul] at tr
  field_simp [hd.ne'] at tr
  let t : ℤ := 2*(r:ℤ)-(Fintype.card V:ℤ)
  have cast_t : (t:ℝ)=2*(r:ℝ)-(Fintype.card V:ℝ) := by simp [t]
  have wt : (Fintype.card V:ℝ)=d*(t:ℝ) := by rw [cast_t]; linarith only [tr]
  have real_sq : (Fintype.card V:ℝ)^2=(k:ℝ)*(t:ℝ)^2 := by
    calc
      (Fintype.card V:ℝ)^2 = (d*(t:ℝ))^2 := congrArg (fun x : ℝ => x^2) wt
      _ = (k:ℝ)*(t:ℝ)^2 := by rw [mul_pow, dd]
  exact ⟨t, by exact_mod_cast real_sq⟩

/-- For defect one and odd degree k, every partner pair is an edge. In the
anti-invariant partner basis the signed adjacency has diagonal −1 and square
kI, while the number of pairs is k*((k−1)/2)+1. These constraints conflict. -/
theorem odd_partner_block_impossible {V : Type*} [Fintype V] [DecidableEq V]
    (S : Matrix V V ℝ) (k b : ℕ) (hk : 1 < k)
    (card : Fintype.card V=k*b+1)
    (square : S*S=(k:ℝ) • (1 : Matrix V V ℝ))
    (trace : S.trace= -(Fintype.card V : ℝ)) : False := by
  obtain ⟨t, ht⟩ := signed_square_trace S k (by omega) square trace
  exact square_residue_one (k:ℤ) (b:ℤ) (Fintype.card V:ℤ) t
    (by exact_mod_cast hk) (by exact_mod_cast card) ht


/-- Matrix induced on vectors antisymmetric under the switch of the two sheets. -/
def antiBlock {V : Type*} (A : Matrix (V × Bool) (V × Bool) ℝ) : Matrix V V ℝ :=
  fun i j => A (i,false) (j,false) - A (i,false) (j,true)

theorem antiBlock_mul {V : Type*} [Fintype V]
    (A B : Matrix (V × Bool) (V × Bool) ℝ)
    (parallel : ∀ i j, B (i,true) (j,true)=B (i,false) (j,false))
    (crossed : ∀ i j, B (i,true) (j,false)=B (i,false) (j,true)) :
    antiBlock (A*B)=antiBlock A * antiBlock B := by
  classical
  ext i j
  simp only [antiBlock, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [parallel, crossed]
  ring

private theorem square_entry {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i j : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) i j=(Fintype.card (G.commonNeighbors i j):ℝ) := by
  classical
  simp only [SimpleGraph.adjMatrix_mul_apply, SimpleGraph.adjMatrix_apply]
  rw [← Set.toFinset_card]
  have sets : (G.commonNeighbors i j).toFinset =
      (G.neighborFinset i).filter (fun u => G.Adj u j) := by
    ext u
    simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.adj_comm]
  rw [sets]
  simp

/-- The graph-facing contradiction after choosing one representative per partner pair.
The assumptions state switch invariance, adjacent partners with zero codegree, and
unit codegree between different pairs. They use only graph adjacency and degrees. -/
theorem odd_partner_graph_impossible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph (V × Bool)) [DecidableRel G.Adj] (k b : ℕ) (hk : 1 < k)
    (card : Fintype.card V=k*b+1)
    (parallel : ∀ i j : V, G.Adj (i,true) (j,true) ↔ G.Adj (i,false) (j,false))
    (crossed : ∀ i j : V, G.Adj (i,true) (j,false) ↔ G.Adj (i,false) (j,true))
    (edge : ∀ i : V, G.Adj (i,false) (i,true))
    (reg : ∀ i : V, G.degree (i,false)=k)
    (partner : ∀ i : V, Fintype.card (G.commonNeighbors (i,false) (i,true))=0)
    (others : ∀ i j : V, i≠j → ∀ a : Bool,
      Fintype.card (G.commonNeighbors (i,false) (j,a))=1) : False := by
  classical
  let A := G.adjMatrix ℝ
  have pp (i j : V) : A (i,true) (j,true)=A (i,false) (j,false) := by
    simp only [A, SimpleGraph.adjMatrix_apply, parallel i j]
  have pc (i j : V) : A (i,true) (j,false)=A (i,false) (j,true) := by
    simp only [A, SimpleGraph.adjMatrix_apply, crossed i j]
  have sq : antiBlock A * antiBlock A = (k:ℝ) • (1 : Matrix V V ℝ) := by
    rw [← antiBlock_mul A A pp pc]
    ext i j
    by_cases same : i=j
    · subst j
      change (G.adjMatrix ℝ * G.adjMatrix ℝ) (i,false) (i,false) -
        (G.adjMatrix ℝ * G.adjMatrix ℝ) (i,false) (i,true) = _
      rw [SimpleGraph.adjMatrix_mul_self_apply_self, reg, square_entry, partner]
      simp
    · change (G.adjMatrix ℝ * G.adjMatrix ℝ) (i,false) (j,false) -
        (G.adjMatrix ℝ * G.adjMatrix ℝ) (i,false) (j,true) = _
      rw [square_entry, square_entry, others i j same false, others i j same true]
      simp [Matrix.one_apply, same]
  have tr : (antiBlock A).trace= -(Fintype.card V:ℝ) := by
    simp [Matrix.trace, Matrix.diag_apply, antiBlock, A, SimpleGraph.adjMatrix_apply, edge]
  exact odd_partner_block_impossible (antiBlock A) k b hk card sq tr

end W68DefectOneQuotient
