import Mathlib

namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

end OrdinalRay


namespace OrdinalRay

open SimpleGraph

/-- A chain of finite simple path segments on mutually disjoint vertex
sets can be concatenated to a ray. Every segment includes its endpoints;
a segment containing just one vertex is allowed. -/
theorem hasRay_of_path_segments {V : Type} (G : SimpleGraph V)
    (last : ℕ → ℕ) (point : ℕ → ℕ → V)
    (unique : ∀ i j a b, a ≤ last i → b ≤ last j →
      point i a = point j b → i = j ∧ a = b)
    (inside : ∀ n k, k < last n → G.Adj (point n k) (point n (k+1)))
    (cross : ∀ n, G.Adj (point n (last n)) (point (n+1) 0)) : HasRay G := by
  let step (p : ℕ × ℕ) := if p.2 < last p.1 then (p.1,p.2+1) else (p.1+1,0)
  let loc : ℕ → ℕ × ℕ := Nat.rec (0,0) (fun _ p => step p)
  have next (n : ℕ) : loc (n+1) = step (loc n) := rfl
  have bound (n : ℕ) : (loc n).2 ≤ last (loc n).1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n _ =>
      rw [next]
      unfold step
      split
      · exact Nat.succ_le_of_lt ‹_›
      · exact Nat.zero_le _
  have increasing : StrictMono (fun n => toLex (loc n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change Prod.Lex (· < ·) (· < ·) (loc n) (loc (n+1))
    rw [next]
    generalize loc n = p
    obtain ⟨a,b⟩ := p
    dsimp [step]
    split
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)
    · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  refine ⟨fun n => point (loc n).1 (loc n).2,?_,?_⟩
  · intro i j eq
    obtain ⟨h,k⟩ := unique _ _ _ _ (bound i) (bound j) eq
    exact increasing.injective (congrArg toLex (Prod.ext h k))
  · intro n
    change G.Adj (point (loc n).1 (loc n).2) (point (loc (n+1)).1 (loc (n+1)).2)
    rw [next]
    generalize h : loc n = p
    obtain ⟨a,b⟩ := p
    have hb : b ≤ last a := by simpa [h] using bound n
    dsimp [step]
    split
    · exact inside a b ‹_›
    · have : b = last a := by omega
      simpa only [this] using cross a

end OrdinalRay

namespace OrdinalRay

open SimpleGraph

/-- Lifting a ray of distinct rows only requires a within-row connection
between its incoming and outgoing endpoints. The connecting finite paths
may have unbounded lengths. -/
theorem hasRay_of_linked_rows {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (row : ℕ → I) (inj : Function.Injective row) (enter leave : ℕ → V)
    (connected : ∀ n, (G.comap (fun x : V => toLex (row n,x))).Reachable (enter n) (leave n))
    (cross : ∀ n, G.Adj (toLex (row n,leave n)) (toLex (row (n+1),enter (n+1)))) :
    HasRay G := by
  classical
  let P (n : ℕ) := (connected n).some.toPath
  let w (n : ℕ) : (G.comap (fun x : V => toLex (row n,x))).Walk (enter n) (leave n) := (P n).val
  apply hasRay_of_path_segments G (fun n => (w n).length)
    (fun n k => toLex (row n,(w n).getVert k))
  · intro i j a b ha hb eq
    have ij : i = j := inj (congrArg (fun v : I ×ₗ V => (ofLex v).1) eq)
    subst j
    exact ⟨rfl,(P i).property.getVert_injOn ha hb
      (congrArg (fun v : I ×ₗ V => (ofLex v).2) eq)⟩
  · intro n k hk
    exact (w n).adj_getVert_succ hk
  · intro n
    simpa only [Walk.getVert_length,Walk.getVert_zero] using cross n

end OrdinalRay

namespace OrdinalRay

universe u

/-- One cell of a finite colouring of an infinite subset of the natural numbers is infinite. -/
theorem infinite_colour_cell {C : Type u} [Finite C] (S : Set ℕ) (large : S.Infinite)
    (colour : ℕ → C) : ∃ c : C, {n : ℕ | n ∈ S ∧ colour n = c}.Infinite := by
  classical
  by_contra h
  have small (c : C) : {n : ℕ | n ∈ S ∧ colour n = c}.Finite := by
    by_contra hc
    exact h ⟨c, hc⟩
  apply large
  apply (Set.finite_iUnion small).subset
  intro n hn
  exact Set.mem_iUnion.mpr ⟨colour n, hn, rfl⟩

/-- Infinite Ramsey for pairs with an arbitrary finite palette. The entries of each pair
are read in subsequence order, so no symmetry assumption on the array is needed. -/
theorem homogeneous_pairs {C : Type u} [Finite C] (colour : ℕ → ℕ → C) :
    ∃ (f : ℕ → ℕ) (c : C), Function.Injective f ∧
      ∀ i j, i < j → colour (f i) (f j) = c := by
  classical
  let Reservoir := {S : Set ℕ // S.Infinite}
  let point (S : Reservoir) := S.property.nonempty.choose
  have mem (S : Reservoir) : point S ∈ S.val := S.property.nonempty.choose_spec
  let tail (S : Reservoir) := S.val \ {point S}
  have large (S : Reservoir) : (tail S).Infinite :=
    S.property.sdiff (Set.finite_singleton _)
  let key (S : Reservoir) := (infinite_colour_cell (tail S) (large S) (colour (point S))).choose
  let next (S : Reservoir) : Reservoir :=
    ⟨{n | n ∈ tail S ∧ colour (point S) n = key S},
      (infinite_colour_cell (tail S) (large S) (colour (point S))).choose_spec⟩
  let seq : ℕ → Reservoir := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun _ S => next S)
  have nested : Antitone (fun i => (seq i).val) := by
    apply antitone_nat_of_succ_le
    intro i n hn
    change n ∈ (next (seq i)).val at hn
    exact hn.1.1
  have later (i j : ℕ) (ij : i < j) : point (seq j) ∈ (next (seq i)).val :=
    nested (Nat.succ_le_of_lt ij) (mem (seq j))
  have apart (i j : ℕ) (ij : i < j) : point (seq i) ≠ point (seq j) := by
    intro eq
    exact (later i j ij).1.2 (Set.mem_singleton_iff.mpr eq.symm)
  obtain ⟨c, hc⟩ := infinite_colour_cell Set.univ Set.infinite_univ (fun i => key (seq i))
  let inds := Nat.nth (fun i => i ∈ (Set.univ : Set ℕ) ∧ key (seq i) = c)
  have inc : StrictMono inds := Nat.nth_strictMono hc
  have same (i : ℕ) : key (seq (inds i)) = c := (Nat.nth_mem_of_infinite hc i).2
  refine ⟨fun i => point (seq (inds i)), c, ?_, ?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (apart _ _ (inc h) eq).elim
    · exact h
    · exact (apart _ _ (inc h) eq.symm).elim
  · intro i j h
    exact (later _ _ (inc h)).2.trans (same i)

end OrdinalRay

namespace OrdinalRay

open Set Ordinal SimpleGraph

/-- Two distinct rows interact when an edge of the original graph runs
between them. The vertices witnessing different interactions may differ. -/
def rowInteraction {I V : Type} (G : SimpleGraph (I ×ₗ V)) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x y : V, G.Adj (toLex (i,x)) (toLex (j,y))
  symm := ⟨fun _ _ ⟨ne, x, y, edge⟩ => ⟨ne.symm, y, x, edge.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end OrdinalRay

namespace OrdinalRay

open SimpleGraph Set

/-- An endpoint of an edge to a different row. -/
def RowEndpoint {I V : Type} (G : SimpleGraph (I ×ₗ V)) (i : I) (x : V) : Prop :=
  ∃ j : I, j ≠ i ∧ ∃ y : V, G.Adj (toLex (i,x)) (toLex (j,y))

/-- The external endpoints of the row are covered by at most k+1 connected
components. Labels on other vertices have no bearing on the condition. -/
def PortClasses {I V : Type} (G : SimpleGraph (I ×ₗ V)) (i : I) (k : ℕ) : Prop :=
  ∃ color : V → Fin (k+1), ∀ x y, RowEndpoint G i x → RowEndpoint G i y →
    color x = color y → (G.comap (fun z : V => toLex (i,z))).Reachable x y

/-- A clique of interacting rows with a uniform finite bound on the number
of components needed for the external endpoints forces an actual ray.
Color the two ends of each crossing and pass to a homogeneous subsequence.
Alternate low and high indices so both endpoints used within an intermediate
row have the same color, even if the two colors on a crossing are different. -/
theorem hasRay_of_finitely_many_port_classes {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (r : ℕ → I) (inj : Function.Injective r)
    (clique : ∀ i j, i < j → (rowInteraction G).Adj (r i) (r j))
    (k : ℕ) (classes : ∀ n, PortClasses G (r n) k) : HasRay G := by
  classical
  choose color connect using classes
  have edge (i j : ℕ) (ne : i ≠ j) :
      ∃ x y : V, G.Adj (toLex (r i,x)) (toLex (r j,y)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact (clique i j h).2
    · exact ((clique j i h).symm).2
  let defaultPoint := (edge 0 1 (by decide)).choose
  have choosePair (i j : ℕ) : ∃ x y : V, i ≠ j → G.Adj (toLex (r i,x)) (toLex (r j,y)) := by
    by_cases ne : i ≠ j
    · obtain ⟨x,y,h⟩ := edge i j ne
      exact ⟨x,y,fun _ => h⟩
    · exact ⟨defaultPoint,defaultPoint,fun h => (ne h).elim⟩
  choose first last crossed using choosePair
  obtain ⟨f,c,distinct,mono⟩ := homogeneous_pairs
    (fun i j => (color i (first i j),color j (last i j)))
  let row (a : ℕ) := r (f a)
  let port (a b : ℕ) := if a < b then first (f a) (f b) else last (f b) (f a)
  have increasing_edge (a b : ℕ) (h : a < b) :
      G.Adj (toLex (row a,port a b)) (toLex (row b,port b a)) := by
    simpa [row,port,h,not_lt.mpr h.le] using crossed (f a) (f b) (distinct.ne h.ne)
  have linked (a b : ℕ) (ne : a ≠ b) : G.Adj (toLex (row a,port a b)) (toLex (row b,port b a)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact increasing_edge a b h
    · exact (increasing_edge b a h).symm
  have external (a b : ℕ) (ne : a ≠ b) : RowEndpoint G (row a) (port a b) :=
    ⟨row b,(inj.comp distinct).ne ne.symm,port b a,linked a b ne⟩
  have tag (a b : ℕ) (ne : a ≠ b) : color (f a) (port a b) = if a < b then c.1 else c.2 := by
    rcases lt_or_gt_of_ne ne with h | h
    · simpa [port,h] using congrArg Prod.fst (mono a b h)
    · simpa [port,not_lt.mpr h.le] using congrArg Prod.snd (mono b a h)
  let z (n : ℕ) := if n % 2 = 0 then n else n+2
  have zi : Function.Injective z := by
    intro a b h
    dsimp only [z] at h
    split_ifs at h <;> omega
  have sameSide (n : ℕ) : z (n+1) < z n ↔ z (n+1) < z (n+2) := by
    dsimp only [z]
    split_ifs <;> omega
  let enter (n : ℕ) : V := Nat.casesOn n (port (z 0) (z 1)) (fun t => port (z (t+1)) (z t))
  let leave (n : ℕ) := port (z n) (z (n+1))
  apply hasRay_of_linked_rows G (fun n => row (z n)) ((inj.comp distinct).comp zi) enter leave
  · intro n
    cases n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n =>
      have back : z (n+1) ≠ z n := zi.ne (by omega)
      have front : z (n+1) ≠ z (n+2) := zi.ne (by omega)
      apply connect (f (z (n+1))) _ _ (external _ _ back) (external _ _ front)
      rw [tag _ _ back,tag _ _ front]
      by_cases lt : z (n+1) < z n
      · simp [lt,(sameSide n).mp lt]
      · have other : ¬ z (n+1) < z (n+2) := fun h => lt ((sameSide n).mpr h)
        simp [lt,other]
  · intro n
    exact linked _ _ (zi.ne (by omega))

end OrdinalRay

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- The interaction graph for a family of rows with individually prescribed vertex types. -/
def dependentRowInteraction {I : Type} {V : I → Type} (G : SimpleGraph (Sigma V)) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x : V i, ∃ y : V j, G.Adj ⟨i,x⟩ ⟨j,y⟩
  symm := ⟨fun _ _ ⟨ne,x,y,h⟩ => ⟨ne.symm,y,x,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩


end OrdinalRay

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- For finite nonempty rows, one vertex at level k suffices in every row of
size at least k+1. At level k all edges meet a row of size exactly k+1. -/
def finiteWidthGraph {I : Type} (a : I → ℕ) (H : SimpleGraph I) :
    SimpleGraph (Σ i, Fin (a i + 1)) where
  Adj z w := z.2.val = w.2.val ∧ (a z.1 = z.2.val ∨ a w.1 = w.2.val) ∧ H.Adj z.1 w.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem finite_width_graph_realizes {I : Type} (a : I → ℕ) (H : SimpleGraph I) :
    dependentRowInteraction (finiteWidthGraph a H) = H := by
  ext i j
  constructor
  · rintro ⟨_,x,y,h⟩
    exact h.2.2
  · intro h
    let k := min (a i) (a j)
    let x : Fin (a i + 1) := ⟨k,Nat.lt_succ_of_le (min_le_left _ _)⟩
    let y : Fin (a j + 1) := ⟨k,Nat.lt_succ_of_le (min_le_right _ _)⟩
    refine ⟨h.ne,x,y,rfl,?_,h⟩
    rcases le_total (a i) (a j) with le | le
    · exact Or.inl (min_eq_left le).symm
    · exact Or.inr (min_eq_right le).symm

theorem finite_width_graph_rayless {I : Type} (a : I → ℕ) (few : ∀ k, {i | a i = k}.Finite)
    (H : SimpleGraph I) : ¬ HasRay (finiteWidthGraph a H) := by
  classical
  rintro ⟨p, inj, step⟩
  let k := (p 0).2.val
  have level (n : ℕ) : (p n).2.val = k := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n).1.symm.trans ih
  have pick (n : ℕ) : ∃ d : Fin 2, a (p (2*n+d.val)).1 = k := by
    rcases (step (2*n)).2.1 with h | h
    · exact ⟨0,by simpa using h.trans (level (2*n))⟩
    · exact ⟨1,h.trans (level (2*n+1))⟩
  choose d good using pick
  let t (n : ℕ) := 2*n+(d n).val
  let c (n : ℕ) : {i | a i = k} := ⟨(p (t n)).1,good n⟩
  let center (i : I) : Σ j, Fin (a j + 1) := ⟨i,Fin.last (a i)⟩
  have center_eq (z : Σ j, Fin (a j + 1)) (h : z.2.val = a z.1) : z = center z.1 := by
    rcases z with ⟨i,v⟩
    exact congrArg (Sigma.mk i) (Fin.ext h)
  have id (n : ℕ) : p (t n) = center (c n).val :=
    center_eq _ ((level (t n)).trans (good n).symm)
  have distinct : Function.Injective c := by
    intro n m h
    have eq := inj ((id n).trans ((congrArg (fun z : {i | a i = k} => center z.val) h).trans (id m).symm))
    have nlt := (d n).isLt
    have mlt := (d m).isLt
    dsimp only [t] at eq
    omega
  have large : ℵ₀ ≤ #({i | a i = k} : Set I) := by
    simpa using Cardinal.mk_le_of_injective distinct
  exact (Cardinal.lt_aleph0_iff_set_finite.mpr (few k)).not_ge large

/-- A clique of uniformly finite rows in a rayless graph has finitely many rows. -/
theorem finite_width_clique_class {I : Type} (a : I → ℕ) (G : SimpleGraph (Σ i, Fin (a i + 1)))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) (k : ℕ) :
    {i | a i = k}.Finite := by
  classical
  by_contra bad
  let B := {i : I | a i = k}
  have : Infinite B := Set.infinite_coe_iff.mpr bad
  let r := Infinite.natEmbedding B
  let e (n : ℕ) : Fin (k+1) ≃ Fin (a (r n).val + 1) := finCongr (by rw [(r n).property])
  let f (z : ℕ ×ₗ Fin (k+1)) : Σ i, Fin (a i + 1) :=
    ⟨(r (ofLex z).1).val,e (ofLex z).1 (ofLex z).2⟩
  have inj : Function.Injective f := by
    rintro ⟨n,x⟩ ⟨m,y⟩ eq
    have nm : n = m := r.injective (Subtype.ext (congrArg Sigma.fst eq))
    subst m
    have xy : x = y := (e n).injective (eq_of_heq (Sigma.mk.inj eq).2)
    cases xy
    rfl
  let K := G.comap f
  have clique (n m : ℕ) (lt : n < m) : (rowInteraction K).Adj n m := by
    have ne : (r n).val ≠ (r m).val := fun h => lt.ne (r.injective (Subtype.ext h))
    have hit : (dependentRowInteraction G).Adj (r n).val (r m).val := by rw [complete]; exact ne
    obtain ⟨x,y,edge⟩ := hit.2
    refine ⟨lt.ne,(e n).symm x,(e m).symm y,?_⟩
    change G.Adj ⟨(r n).val,(e n) ((e n).symm x)⟩ ⟨(r m).val,(e m) ((e m).symm y)⟩
    simpa only [Equiv.apply_symm_apply] using edge
  have classes (n : ℕ) : PortClasses K n k := by
    refine ⟨id,?_⟩
    intro x y _ _ h
    exact (show x = y from h) ▸ SimpleGraph.Reachable.refl _
  obtain ⟨p, distinct, edges⟩ := hasRay_of_finitely_many_port_classes K id Function.injective_id clique k classes
  exact rayless ⟨f ∘ p,inj.comp distinct,edges⟩

/-- All graphs are realizable with these finite, nonempty prescribed rows
exactly when every individual finite row size occurs only finitely often. -/
theorem all_finite_row_graphs_iff {I : Type} (a : I → ℕ) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (Σ i, Fin (a i + 1)),
      ¬ HasRay G ∧ dependentRowInteraction G = H) ↔ ∀ k, {i | a i = k}.Finite := by
  constructor
  · intro all
    obtain ⟨G,rayless,complete⟩ := all ⊤
    exact finite_width_clique_class a G rayless complete
  · intro few H
    exact ⟨finiteWidthGraph a H,finite_width_graph_rayless a few H,finite_width_graph_realizes a H⟩

end OrdinalRay

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Restriction to chosen rows, with any rowwise change of coordinates,
preserves a complete crossing graph and the absence of rays. -/
theorem complete_row_restriction {I J : Type} {V : I → Type} {W : J → Type}
    (e : J ↪ I) (d : ∀ j, W j ≃ V (e j)) (G : SimpleGraph (Sigma V))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) :
    ∃ K : SimpleGraph (Sigma W), ¬ HasRay K ∧ dependentRowInteraction K = ⊤ := by
  let f (z : Sigma W) : Sigma V := ⟨e z.1,d z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := e.injective (congrArg Sigma.fst eq)
    subst j
    exact congrArg (Sigma.mk i) ((d i).injective (eq_of_heq (Sigma.mk.inj eq).2))
  refine ⟨G.comap f,?_,?_⟩
  · rintro ⟨p,distinct,edge⟩
    exact rayless ⟨f ∘ p,inj.comp distinct,edge⟩
  · ext i j
    constructor
    · exact fun h => h.1
    · intro ne
      have hit : (dependentRowInteraction G).Adj (e i) (e j) := by
        rw [complete]; exact fun eq => ne (e.injective eq)
      obtain ⟨x,y,edge⟩ := hit.2
      refine ⟨ne,(d i).symm x,(d j).symm y,?_⟩
      change G.Adj ⟨e i,d i ((d i).symm x)⟩ ⟨e j,d j ((d j).symm y)⟩
      simpa only [Equiv.apply_symm_apply] using edge


end OrdinalRay

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Choosing a subfamily takes the induced crossing graph on its indices. -/
theorem restrict_row_interactions {I J : Type} {V : I → Type} (e : J ↪ I)
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ K : SimpleGraph (Σ j, V (e j)), ¬ HasRay K ∧
      dependentRowInteraction K = (dependentRowInteraction G).comap e := by
  let f (z : Σ j, V (e j)) : Sigma V := ⟨e z.1,z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := e.injective (congrArg Sigma.fst eq)
    subst j
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj eq).2)
  refine ⟨G.comap f,?_,?_⟩
  · rintro ⟨p,distinct,edge⟩
    exact rayless ⟨f ∘ p,inj.comp distinct,edge⟩
  · ext i j
    exact ⟨fun h => ⟨fun eq => h.1 (e.injective eq),h.2⟩,
      fun h => ⟨fun eq => h.1 (congrArg e eq),h.2⟩⟩

/-- An infinite class of rows of a fixed positive finite width contains
infinitely many pairwise noninteracting whole rows in every rayless graph. -/
theorem infinite_independent_rows_of_finite_width {I : Type} {V : I → Type} (k : ℕ)
    (B : Set I) (many : B.Infinite) (size : ∀ i ∈ B, #(V i) = ((k+1 : ℕ) : Cardinal))
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ S : Set I, S ⊆ B ∧ S.Infinite ∧ (dependentRowInteraction G).IsIndepSet S := by
  classical
  let _ : Infinite B := Set.infinite_coe_iff.mpr many
  let r : ℕ ↪ I := (Infinite.natEmbedding B).trans ⟨Subtype.val,Subtype.val_injective⟩
  have rb (n : ℕ) : r n ∈ B := (Infinite.natEmbedding B n).property
  let H := dependentRowInteraction G
  let col (n m : ℕ) : Bool := decide (H.Adj (r n) (r m))
  obtain ⟨v,c,vinj,same⟩ := homogeneous_pairs col
  let e : ℕ ↪ I := ⟨r ∘ v,r.injective.comp vinj⟩
  have below {n m : ℕ} (lt : n < m) : H.Adj (e n) (e m) ↔ c = true := by
    have h : decide (H.Adj (e n) (e m)) = c := same n m lt
    rw [← h,decide_eq_true_eq]
  have hom {n m : ℕ} (ne : n ≠ m) : H.Adj (e n) (e m) ↔ c = true := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact below lt
    · exact (H.adj_comm _ _).trans (below gt)
  cases hc : c with
  | false =>
    refine ⟨Set.range e,?_,Set.infinite_range_of_injective e.injective,?_⟩
    · rintro _ ⟨n,rfl⟩; exact rb (v n)
    · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ ne edge
      have eq := (hom (fun h => ne (congrArg e h))).mp edge
      simp [hc] at eq
  | true =>
    obtain ⟨K,ray,cross⟩ := restrict_row_interactions e G rayless
    have top : dependentRowInteraction K = ⊤ := by
      ext n m
      constructor
      · exact fun h => h.1
      · intro ne
        rw [cross]
        exact (hom ne).mpr hc
    let d (n : ℕ) : Fin (k+1) ≃ V (e n) :=
      (Cardinal.eq.mp (by simpa using (size (e n) (rb (v n))).symm)).some
    obtain ⟨K',ray',top'⟩ := complete_row_restriction (Function.Embedding.refl ℕ) d K ray top
    have finite := finite_width_clique_class (fun _ : ℕ => k) K' ray' top' k
    have small : (Set.univ : Set ℕ).Finite := by simpa using finite
    exact (Set.infinite_univ small).elim


end OrdinalRay

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- A family of finite patterns of a fixed positive size in a rayless graph
avoids every finite set exactly when it contains countably many disjoint
copies with no edges between different copies. The property of one copy
may depend on its individual ordered vertices. -/
theorem finite_pattern_packing_iff {I : Type} (G : SimpleGraph I) (ray : ¬ HasRay G)
    (k : ℕ) (P : (Fin (k+1) ↪ I) → Prop) :
    (∀ C : Finset I, ∃ e, P e ∧ ∀ a, e a ∉ C) ↔
      ∃ e : ℕ → (Fin (k+1) ↪ I), (∀ i, P (e i)) ∧
        ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b ∧ ¬ G.Adj (e i a) (e j b) := by
  classical
  constructor
  · intro free
    choose pick good outside using free
    let pool : ℕ → Finset I := Nat.rec ∅ (fun _ C => C ∪ Finset.univ.image (pick C))
    let e (n : ℕ) := pick (pool n)
    have mono : Monotone pool := monotone_nat_of_le_succ (fun _ => Finset.subset_union_left)
    have sep {n m : ℕ} (lt : n < m) (a b : Fin (k+1)) : e n a ≠ e m b := by
      have mem : e n a ∈ pool (n+1) := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a,Finset.mem_univ a,rfl⟩)
      intro eq
      exact outside (pool m) b (eq ▸ mono (Nat.succ_le_of_lt lt) mem)
    have apart {n m : ℕ} (ne : n ≠ m) (a b : Fin (k+1)) : e n a ≠ e m b := by
      rcases lt_or_gt_of_ne ne with h | h
      · exact sep h a b
      · exact (sep h b a).symm
    let v (z : Σ _ : ℕ, Fin (k+1)) := e z.1 z.2
    have inj : Function.Injective v := by
      rintro ⟨n,a⟩ ⟨m,b⟩ eq
      have nm : n = m := by by_contra ne; exact apart ne a b eq
      subst m
      exact congrArg (Sigma.mk n) ((e n).injective eq)
    let K := G.comap v
    have rayK : ¬ HasRay K := by
      rintro ⟨f,distinct,edge⟩
      exact ray ⟨v ∘ f,inj.comp distinct,edge⟩
    obtain ⟨S,_,many,ind⟩ := infinite_independent_rows_of_finite_width
      (V := fun _ : ℕ => Fin (k+1)) k Set.univ Set.infinite_univ (by intros; simp) K rayK
    let _ : Infinite S := Set.infinite_coe_iff.mpr many
    let t := Infinite.natEmbedding S
    refine ⟨fun n => e (t n).val,fun n => good _,?_⟩
    intro i j ne a b
    have ij : (t i).val ≠ (t j).val := fun h => ne (t.injective (Subtype.ext h))
    exact ⟨apart ij a b,fun edge => ind (t i).property (t j).property ij ⟨ij,a,b,edge⟩⟩
  · rintro ⟨e,good,apart⟩ C
    by_contra no
    have meets (n : ℕ) : ∃ a, e n a ∈ C := by
      by_contra h
      exact no ⟨e n,good n,fun a ha => h ⟨a,ha⟩⟩
    choose a hit using meets
    let f : ℕ → (C : Set I) := fun n => ⟨e n (a n),hit n⟩
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact (apart i j ne (a i) (a j)).1 (congrArg (fun x : (C : Set I) => x.val) eq)
    exact (Cardinal.lt_aleph0_iff_set_finite.mpr C.finite_toSet).not_ge
      (by simpa using Cardinal.mk_le_of_injective inj)

end OrdinalRay


namespace OrdinalRay

open Ordinal Set

/-- Deleting a point preserves the type of a well-ordered subset with
no last element. Shift each point from the deletion onward to its immediate
successor in the subset's own order. -/
theorem typeLT_delete_one_of_prelimit {V : Type} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (lim : Order.IsSuccPrelimit (typeLT S)) (v : V) :
    typeLT (S \ {v} : Set V) = typeLT S := by
  classical
  let : NoMaxOrder S := Ordinal.isSuccPrelimit_type_lt_iff.mp lim
  have existsNext (a : S) : ∃ b : S, a < b ∧ ∀ c : S, a < c → b ≤ c := by
    obtain ⟨b,hb,least⟩ := wellFounded_lt.has_min (Set.Ioi a) (exists_gt a)
    exact ⟨b,hb,fun c hc => le_of_not_gt (least c hc)⟩
  choose next greater smallest using existsNext
  let f (x : S) : S := if x.val < v then x else next x
  have avoids (x : S) : (f x).val ≠ v := by
    by_cases before : x.val < v
    · simpa only [f,before,↓reduceIte] using before.ne
    · have le : v ≤ x.val := le_of_not_gt before
      simpa only [f,before,↓reduceIte] using (show v < (next x).val from le.trans_lt (greater x)).ne'
  have mono : StrictMono f := by
    intro x y xy
    by_cases before : y.val < v
    · have bx : x.val < v := (show x.val < y.val from xy).trans before
      simpa only [f,before,bx,↓reduceIte] using xy
    · by_cases bx : x.val < v
      · simpa only [f,before,bx,↓reduceIte] using xy.trans (greater y)
      · simpa only [f,before,bx,↓reduceIte] using (smallest x y xy).trans_lt (greater y)
  let g (x : S) : (S \ {v} : Set V) := ⟨(f x).val,(f x).property,avoids x⟩
  have lower : typeLT S ≤ typeLT (S \ {v} : Set V) := Ordinal.type_le_iff'.mpr
    ⟨RelEmbedding.ofMonotone g (fun _ _ h => mono h)⟩
  have upper : typeLT (S \ {v} : Set V) ≤ typeLT S := Ordinal.type_le_iff'.mpr
    ⟨RelEmbedding.ofMonotone (fun x : (S \ {v} : Set V) => (⟨x.val,x.property.1⟩ : S)) (fun _ _ h => h)⟩
  exact upper.antisymm lower

/-- Every finite deletion preserves any zero or limit order type, including
decomposable uncountable ordinals. -/
theorem typeLT_delete_finite_of_prelimit {V : Type} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (lim : Order.IsSuccPrelimit (typeLT S)) (F : Finset V) :
    typeLT (S \ (F : Set V) : Set V) = typeLT S := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have eq : S \ (↑(∅ : Finset V) : Set V) = S := by
      ext a
      exact ⟨fun h => h.1,fun h => ⟨h,Finset.notMem_empty a⟩⟩
    rw [eq]
  | @insert v F _ ih =>
    have eq : (S \ (↑(insert v F) : Set V)) = (S \ (F : Set V)) \ {v} := by
      ext x
      simp only [Set.mem_sdiff,Finset.mem_coe,Finset.mem_insert,Set.mem_singleton_iff]
      tauto
    rw [eq,typeLT_delete_one_of_prelimit _ (ih ▸ lim) v,ih]

end OrdinalRay


namespace OrdinalRay

open Set Ordinal SimpleGraph

/-- Encoding an edge by its two labelled endpoints makes nonindependence
an instance of a finite-pattern predicate. -/
theorem edge_embedding_iff {I : Type} (G : SimpleGraph I) (U : Set I) :
    (∃ e : Fin 2 ↪ I, G.Adj (e 0) (e 1) ∧ ∀ a, e a ∈ U) ↔ ¬ G.IsIndepSet U := by
  classical
  constructor
  · rintro ⟨e,edge,inside⟩ ind
    exact ind (inside 0) (inside 1) edge.ne edge
  · intro fails
    by_contra none
    apply fails
    intro x hx y hy ne edge
    let f (a : Fin 2) := if a = 0 then x else y
    have inj : Function.Injective f := by
      intro a b eq
      fin_cases a <;> fin_cases b <;> simp_all [f]
    let e : Fin 2 ↪ I := ⟨f,inj⟩
    apply none
    refine ⟨e,?_,?_⟩
    · simpa [e,f] using edge
    · intro a
      fin_cases a <;> simp [e,f,hx,hy]

/-- In a rayless graph, having no finite vertex cover is equivalent to
containing a countably infinite induced matching. -/
theorem induced_matching_iff_no_finite_cover {I : Type} (G : SimpleGraph I) (ray : ¬ HasRay G) :
    (∃ e : ℕ → (Fin 2 ↪ I), (∀ i, G.Adj (e i 0) (e i 1)) ∧
      ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b ∧ ¬ G.Adj (e i a) (e j b)) ↔
    ¬ ∃ C : Finset I, ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C := by
  classical
  rw [← finite_pattern_packing_iff G ray 1 (fun e => G.Adj (e 0) (e 1))]
  constructor
  · rintro copies ⟨C,cover⟩
    obtain ⟨e,h,miss⟩ := copies C
    exact (cover _ _ h).elim (miss 0) (miss 1)
  · intro no C
    apply (edge_embedding_iff G ((C : Set I)ᶜ)).mpr
    intro ind
    apply no
    refine ⟨C,?_⟩
    intro x y edge
    by_contra neither
    exact ind (fun hx => neither (Or.inl hx)) (fun hy => neither (Or.inr hy)) edge.ne edge

/-- Every full suborder of a rayless counterexample at a limit order type
contains an induced infinite matching. All matching edges and all pairwise
nonedges are in the original graph. -/
theorem induced_matching_in_every_full_suborder {I : Type} [LinearOrder I] [WellFoundedLT I]
    (lim : Order.IsSuccPrelimit (typeLT I)) (G : SimpleGraph I) (ray : ¬ HasRay G)
    (bad : ∀ S : Set I, typeLT S = typeLT I → ¬ G.IsIndepSet S)
    (T : Set I) (full : typeLT T = typeLT I) :
    ∃ e : ℕ → (Fin 2 ↪ I), (∀ i, G.Adj (e i 0) (e i 1) ∧ ∀ a, e i a ∈ T) ∧
      ∀ i j, i ≠ j → ∀ a b, e i a ≠ e j b ∧ ¬ G.Adj (e i a) (e j b) := by
  apply (finite_pattern_packing_iff G ray 1 (fun e => G.Adj (e 0) (e 1) ∧ ∀ a, e a ∈ T)).mp
  intro C
  let U := T \ (C : Set I)
  have ord : typeLT U = typeLT I :=
    (typeLT_delete_finite_of_prelimit T (full ▸ lim) C).trans full
  obtain ⟨e,edge,inside⟩ := (edge_embedding_iff G U).mpr (bad U ord)
  exact ⟨e,⟨edge,fun a => (inside a).1⟩,fun a => (inside a).2⟩

end OrdinalRay

#print axioms OrdinalRay.edge_embedding_iff
#print axioms OrdinalRay.induced_matching_iff_no_finite_cover
#print axioms OrdinalRay.induced_matching_in_every_full_suborder

#eval Lean.versionString
