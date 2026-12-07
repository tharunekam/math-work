import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.SymmetricFubini
open Set Filter SimpleGraph
universe u
variable {I V B : Type u}

def Regular (D : Ultrafilter I) : Prop :=
  ∃ A : I → Set I, (∀ i, A i ∈ D) ∧ ∀ j, {i | j ∈ A i}.Finite

def FullSize (D : Ultrafilter I) : Prop :=
  ∀ S : Set I, S ∈ D → ∃ e : I ↪ I, ∀ i, e i ∈ S

def Sparse (H : SimpleGraph B) (rank : B → ℕ) : Prop :=
  ∀ y, {x : B | H.Adj x y ∧ rank x < rank y}.Finite

def Forward (D : Ultrafilter I) (H : SimpleGraph B) (f g : I → B) : Prop :=
  ∀ᶠ i in (D : Filter I), ∀ᶠ j in (D : Filter I), H.Adj (f i) (g j)

def mutualGraph (D : Ultrafilter I) (H : SimpleGraph B) (points : V → I → B) : SimpleGraph V where
  Adj v w := v ≠ w ∧ Forward D H (points v) (points w) ∧ Forward D H (points w) (points v)
  symm := ⟨fun {_ _} h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A single directed incidence on two copies of D forces regularity.
The rank on the right-hand copy tends to infinity. -/
theorem regular_of_forward (D : Ultrafilter I) (full : FullSize D) (H : SimpleGraph B)
    (rank : B → ℕ) (sparse : Sparse H rank) (f : I ↪ B) (g : I → B)
    (deep : Tendsto (rank ∘ g) (D : Filter I) atTop) (edge : Forward D H f g) :
    Regular D := by
  classical
  let S : Set I := {i | ∀ᶠ j in (D : Filter I), H.Adj (f i) (g j)}
  obtain ⟨e,good⟩ := full S edge
  let A (i : I) : Set I := {j | H.Adj (f (e i)) (g j) ∧ rank (f (e i)) < rank (g j)}
  refine ⟨A,?_,?_⟩
  · intro i
    exact (good i).and (deep.eventually (eventually_gt_atTop _))
  · intro j
    exact (sparse (g j)).preimage (f.injective.comp e.injective).injOn

def Step (G : SimpleGraph V) (tag : V × I → I) (A : I → Set I) (h : I → ℕ)
    (x y : V × I) : Prop := h x.2 < h y.2 ∧ G.Adj x.1 y.1 ∧ y.2 ∈ A (tag x)

def base (G : SimpleGraph V) (tag : V × I → I) (A : I → Set I) (h : I → ℕ) :
    SimpleGraph (V × I) where
  Adj x y := Step G tag A h x y ∨ Step G tag A h y x
  symm := ⟨fun {_ _} xy => xy.symm⟩
  loopless := ⟨by intro x xx; rcases xx with xx | xx <;> exact (lt_irrefl _) xx.1⟩

theorem base_sparse (G : SimpleGraph V) (tag : V × I ↪ I) (A : I → Set I)
    (small : ∀ j, {i | j ∈ A i}.Finite) (h : I → ℕ) :
    Sparse (base G tag A h) (h ∘ Prod.snd) := by
  intro y
  apply ((small y.2).preimage tag.injective.injOn).subset
  rintro x ⟨adj,lt⟩
  rcases adj with adj | adj
  · exact adj.2.2
  · exact False.elim ((not_lt_of_ge lt.le) adj.1)

theorem base_projects (G : SimpleGraph V) (tag : V × I → I) (A : I → Set I) (h : I → ℕ)
    {x y} (edge : (base G tag A h).Adj x y) : G.Adj x.1 y.1 := by
  rcases edge with adj | adj
  · exact adj.2.1
  · exact adj.2.1.symm

theorem forward_iff (D : Ultrafilter I) (G : SimpleGraph V) (tag : V × I → I)
    (A : I → Set I) (large : ∀ i, A i ∈ D) (h : I → ℕ)
    (deep : Tendsto h (D : Filter I) atTop) (v w : V) :
    Forward D (base G tag A h) (Prod.mk v) (Prod.mk w) ↔ G.Adj v w := by
  constructor
  · intro e
    obtain ⟨i,hi⟩ := e.exists
    obtain ⟨j,hj⟩ := hi.exists
    exact base_projects G tag A h hj
  · intro edge
    apply Filter.Eventually.of_forall
    intro i
    filter_upwards [large (tag (v,i)),deep.eventually (eventually_gt_atTop (h i))] with j mem lt
    exact Or.inl ⟨lt,edge,mem⟩

/-- For a regular ultrafilter every graph on the given indexable vertex set is recovered
in both directions, in the same height profile and without a linear order on V. -/
theorem universal_of_regular (D : Ultrafilter I) (reg : Regular D) (G : SimpleGraph V)
    (tag : V × I ↪ I) (h : I → ℕ) (deep : Tendsto h (D : Filter I) atTop) :
    ∃ H : SimpleGraph (V × I), mutualGraph D H Prod.mk = G ∧ Sparse H (h ∘ Prod.snd) ∧
      (∀ x y, H.Adj x y → h x.2 ≠ h y.2) ∧ (∀ x y, H.Adj x y → G.Adj x.1 y.1) := by
  obtain ⟨A,large,small⟩ := reg
  refine ⟨base G tag A h,?_,base_sparse G tag A small h,?_,fun _ _ => base_projects G tag A h⟩
  · ext v w
    change (v ≠ w ∧ _ ∧ _) ↔ G.Adj v w
    rw [forward_iff D G tag A large h deep,forward_iff D G tag A large h deep]
    exact ⟨fun e => e.2.1,fun e => ⟨e.ne,e,e.symm⟩⟩
  · intro x y edge
    rcases edge with e | e
    · exact ne_of_lt e.1
    · exact ne_of_gt e.1


/-- A single forward edge between two copies of a full-size ultrafilter on a sparse
base is equivalent to regularity when a divergent depth has been prescribed. -/
theorem regular_iff_one_edge [Infinite I] (D : Ultrafilter I) (full : FullSize D)
    (h : I → ℕ) (deep : Tendsto h (D : Filter I) atTop) :
    Regular D ↔ ∃ (H : SimpleGraph (I × I)) (f : I ↪ I × I) (g : I ↪ I × I),
      Sparse H (h ∘ Prod.snd) ∧ (∀ i, (g i).2 = i) ∧ Forward D H f g := by
  classical
  constructor
  · intro reg
    obtain ⟨a,b,ne⟩ := exists_pair_ne I
    obtain ⟨A,large,small⟩ := reg
    have card : Cardinal.mk (I × I) = Cardinal.mk I := by
      simpa only [Cardinal.mk_prod,Cardinal.lift_id] using
        Cardinal.mul_eq_self (Cardinal.aleph0_le_mk I)
    let tag : I × I ≃ I := Classical.choice (Cardinal.eq.mp card)
    let G : SimpleGraph I := ⊤
    let first (v : I) : I ↪ I × I := ⟨Prod.mk v,fun _ _ e => congrArg Prod.snd e⟩
    refine ⟨base G tag A h,first a,first b,base_sparse G tag.toEmbedding A small h,fun _ => rfl,?_⟩
    exact (forward_iff D G tag A large h deep a b).2 ne
  · rintro ⟨H,f,g,sparse,level,edge⟩
    apply regular_of_forward D full H (h ∘ Prod.snd) sparse f g _ edge
    have eq : (h ∘ Prod.snd) ∘ g = h := funext fun i => congrArg h (level i)
    rw [eq]
    exact deep


/-- An arbitrary free ultrafilter on the natural numbers can be prescribed as the
depth distribution. Cofinal finite supports control regularity independently. -/
def depthProduct (D₀ : Ultrafilter (Finset V)) (p : Ultrafilter ℕ) :
    Ultrafilter (Finset V × ℕ) := D₀.bind fun s => p.map (Prod.mk s)

theorem depth_distribution (D₀ : Ultrafilter (Finset V)) (p : Ultrafilter ℕ) :
    (depthProduct D₀ p).map Prod.snd = p := by
  apply Ultrafilter.ext
  intro S
  change (∀ᶠ _ in (D₀ : Filter (Finset V)), S ∈ p) ↔ S ∈ p
  exact eventually_const

theorem depth_regular (D₀ : Ultrafilter (Finset V))
    (fine : (D₀ : Filter (Finset V)) ≤ atTop) (p : Ultrafilter ℕ)
    (tag : Finset V × ℕ ↪ V) : Regular (depthProduct D₀ p) := by
  refine ⟨fun i => {j | tag i ∈ j.1},?_,?_⟩
  · intro i
    change ∀ᶠ s in (D₀ : Filter (Finset V)), ∀ᶠ _ in (p : Filter ℕ), tag i ∈ s
    exact ((eventually_finset_mem_atTop (tag i)).filter_mono fine).mono
      (fun s hit => Eventually.of_forall (fun _ => hit))
  · intro j
    exact j.1.finite_toSet.preimage tag.injective.injOn

theorem prescribed_depth [Infinite V] (G : SimpleGraph V) (p : Ultrafilter ℕ)
    (free : (p : Filter ℕ) ≤ atTop) :
    ∃ (D : Ultrafilter (Finset V × ℕ)) (H : SimpleGraph (V × (Finset V × ℕ))),
      Regular D ∧ D.map Prod.snd = p ∧ mutualGraph D H Prod.mk = G ∧
      Sparse H (fun x => x.2.2) ∧ (∀ x y, H.Adj x y → x.2.2 ≠ y.2.2) ∧
      ∀ x y, H.Adj x y → G.Adj x.1 y.1 := by
  classical
  have ci : Cardinal.mk (Finset V × ℕ) = Cardinal.mk V := by
    simp only [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_finset_of_infinite,
      Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk V)
  have ct : Cardinal.mk (V × (Finset V × ℕ)) = Cardinal.mk V := by
    simpa only [Cardinal.mk_prod,Cardinal.lift_id,← ci] using
      Cardinal.mul_eq_self (Cardinal.aleph0_le_mk (Finset V × ℕ))
  let e : Finset V × ℕ ≃ V := Classical.choice (Cardinal.eq.mp ci)
  let t : V × (Finset V × ℕ) ≃ V := Classical.choice (Cardinal.eq.mp ct)
  let D₀ : Ultrafilter (Finset V) := Ultrafilter.of atTop
  let D := depthProduct D₀ p
  have r : Regular D := depth_regular D₀ (Ultrafilter.of_le _) p e.toEmbedding
  have dist : D.map Prod.snd = p := depth_distribution D₀ p
  have deep : Tendsto Prod.snd (D : Filter (Finset V × ℕ)) atTop := by
    change ((D.map Prod.snd : Ultrafilter ℕ) : Filter ℕ) ≤ atTop
    rw [dist]
    exact free
  obtain ⟨H,hH,hs,hp,hg⟩ := universal_of_regular D r G (t.trans e.symm).toEmbedding Prod.snd deep
  exact ⟨D,H,r,dist,hH,hs,hp,hg⟩

end W868.SymmetricFubini
#print axioms W868.SymmetricFubini.regular_of_forward
#print axioms W868.SymmetricFubini.base_sparse
#print axioms W868.SymmetricFubini.base_projects
#print axioms W868.SymmetricFubini.forward_iff
#print axioms W868.SymmetricFubini.universal_of_regular
#print axioms W868.SymmetricFubini.regular_iff_one_edge
#print axioms W868.SymmetricFubini.depth_distribution
#print axioms W868.SymmetricFubini.depth_regular
#print axioms W868.SymmetricFubini.prescribed_depth
