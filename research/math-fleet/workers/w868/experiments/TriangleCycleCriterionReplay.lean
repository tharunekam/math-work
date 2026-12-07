import Mathlib
set_option autoImplicit false
namespace Erdos595
open SimpleGraph Set
def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i
end Erdos595
namespace W868.TracePrecolouring
open SimpleGraph
variable {V : Type*}

/-- Colours are symmetric on ordered endpoint pairs; values on nonedges are irrelevant. -/
structure Good (G : SimpleGraph V) (c : V → V → ℕ) : Prop where
  sym : ∀ x y, c x y = c y x
  noTri : ∀ x y z n, G.Adj x y → G.Adj x z → G.Adj y z →
    c x y = n → c x z = n → c y z = n → False

def Covered (G : SimpleGraph V) : Prop := ∃ c, Good G c

private noncomputable def firstLayer (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ n, P n then Nat.find h else 0

private theorem firstLayer_spec {P : ℕ → Prop} (h : ∃ n, P n) :
    P (firstLayer P) := by
  classical
  dsimp only [firstLayer]
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem covered_of_layers (G : SimpleGraph V) (L : ℕ → SimpleGraph V)
    (safe : ∀ n, (L n).CliqueFree 3)
    (cover : ∀ x y, G.Adj x y → ∃ n, (L n).Adj x y) : Covered G := by
  let c x y := firstLayer fun n => (L n).Adj x y
  refine ⟨c, ⟨?_, ?_⟩⟩
  · intro x y
    exact congrArg firstLayer (funext fun n => propext ((L n).adj_comm x y))
  · intro x y z n xy xz yz ax bx cx
    have h₁ : (L (c x y)).Adj x y := firstLayer_spec (cover x y xy)
    have h₂ : (L (c x z)).Adj x z := firstLayer_spec (cover x z xz)
    have h₃ : (L (c y z)).Adj y z := firstLayer_spec (cover y z yz)
    rw [ax] at h₁
    rw [bx] at h₂
    rw [cx] at h₃
    classical
    exact safe n {x,y,z} (is3Clique_triple_iff.mpr ⟨h₁,h₂,h₃⟩)

end W868.TracePrecolouring
namespace W868.OnlineHistories
open W868.TracePrecolouring
theorem covers_iff {V : Type*} (G : SimpleGraph V) :
    Covered G ↔ Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  constructor
  · rintro ⟨c,good⟩
    let L (i : ℕ) : SimpleGraph V := {
      Adj := fun x y => G.Adj x y ∧ c x y = i
      symm := ⟨fun x y h => ⟨h.1.symm,(good.sym y x).trans h.2⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    refine ⟨L,?_,?_⟩
    · intro i t clique
      obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp clique
      exact good.noTri x y z i xy.1 xz.1 yz.1 xy.2 xz.2 yz.2
    · ext x y
      rw [SimpleGraph.iSup_adj]
      exact ⟨fun e => ⟨c x y,e,rfl⟩,fun ⟨_,e⟩ => e.1⟩
  · rintro ⟨L,free,rfl⟩
    exact covered_of_layers _ L free (fun _ _ e => SimpleGraph.iSup_adj.mp e)

end W868.OnlineHistories
namespace W868.HyperforestEscape

variable {F E : Type*}

/-- A path from an edge to an edge unassigned by the transversal.
A step may use any edge of the face represented at its starting point. -/
inductive ExitPath (r : F → E) (face : F → Finset E) : ℕ → E → Prop where
  | root (x : E) (h : ∀ t, r t ≠ x) : ExitPath r face 0 x
  | step (t : F) (y : E) {n : ℕ} (hy : y ∈ face t) (h : ExitPath r face n y) :
      ExitPath r face (n + 1) (r t)

private theorem unroll {r : F → E} {face : F → Finset E} {n : ℕ} {x : E}
    (h : ExitPath r face n x) :
    (n = 0 ∧ ∀ t, r t ≠ x) ∨
    ∃ m t y, n = m + 1 ∧ x = r t ∧ y ∈ face t ∧ ExitPath r face m y := by
  cases h with
  | root x h => exact Or.inl ⟨rfl, h⟩
  | step t y hy h => exact Or.inr ⟨_, t, y, rfl, rfl, hy, h⟩

/-- Strict Hall expansion prevents a closed set of assigned representatives. -/
theorem exits_exist [Fintype F] [DecidableEq E] {face : F → Finset E} (r : F → E)
    (expand : ∀ s : Finset F, s.Nonempty → s.card < (s.biUnion face).card) :
    ∀ x, ∃ n, ExitPath r face n x := by
  classical
  let bad := Finset.univ.filter (fun t : F => ¬ ∃ n, ExitPath r face n (r t))
  have outside (x : E) (hx : ∀ t ∈ bad, r t ≠ x) : ∃ n, ExitPath r face n x := by
    by_cases h : ∃ t, r t = x
    · obtain ⟨t, rfl⟩ := h
      by_contra hbad
      exact hx t (by simpa [bad] using hbad) rfl
    · exact ⟨0, .root x (by simpa only [not_exists] using h)⟩
  by_cases hn : bad.Nonempty
  · have hnot : ¬ bad.biUnion face ⊆ bad.image r := by
      intro h
      have hle := (Finset.card_le_card h).trans Finset.card_image_le
      exact (Nat.not_le_of_gt (expand bad hn)) hle
    obtain ⟨y, hy, hr⟩ := Finset.not_subset.mp hnot
    obtain ⟨t, ht, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨n, he⟩ := outside y (fun s hs heq => hr (Finset.mem_image.mpr ⟨s, hs, heq⟩))
    have hbad : ¬ ∃ k, ExitPath r face k (r t) := (Finset.mem_filter.mp ht).2
    exact (hbad ⟨n + 1, .step t y hy he⟩).elim
  · exact fun x => outside x fun t ht => (hn ⟨t, ht⟩).elim

/-- An injective assignment and strict expansion give an actual two-colouring
by the parity of the shortest escape path from each edge. -/
theorem bicolour_of_transversal [Fintype F] [DecidableEq E] (face : F → Finset E)
    (r : F → E) (hinj : Function.Injective r) (hr : ∀ t, r t ∈ face t)
    (expand : ∀ s : Finset F, s.Nonempty → s.card < (s.biUnion face).card) :
    ∃ c : E → Fin 2, ∀ t, ∃ x ∈ face t, ∃ y ∈ face t, c x ≠ c y := by
  classical
  have h := exits_exist r expand
  let d := fun x => Nat.find (h x)
  have shortest (x : E) : ExitPath r face (d x) x := Nat.find_spec (h x)
  let c : E → Fin 2 := fun x => ⟨d x % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, fun t => ?_⟩
  rcases unroll (shortest (r t)) with ⟨_, hroot⟩ | ⟨m, s, y, hm, hs, hy, hpath⟩
  · exact (hroot t rfl).elim
  · have hts : t = s := hinj hs
    subst s
    have h₁ : d y ≤ m := Nat.find_min' (h y) hpath
    have h₂ : d (r t) ≤ d y + 1 := Nat.find_min' (h (r t)) (.step t y hy (shortest y))
    refine ⟨r t, hr t, y, hy, fun heq => ?_⟩
    have eqmod : d (r t) % 2 = d y % 2 := congrArg Fin.val heq
    omega

/-- Every strictly Hall-expanding finite indexed family of finite sets
admits a single colouring making every set nonmonochromatic. -/
theorem bicolour_of_strict_hall [Finite F] [DecidableEq E] (face : F → Finset E)
    (expand : ∀ s : Finset F, s.Nonempty → s.card < (s.biUnion face).card) :
    ∃ c : E → Fin 2, ∀ t, ∃ x ∈ face t, ∃ y ∈ face t, c x ≠ c y := by
  classical
  let _ := Fintype.ofFinite F
  have weak (s : Finset F) : s.card ≤ (s.biUnion face).card := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · exact (expand s hs).le
  obtain ⟨r, hi, hr⟩ := HallMarriageTheorem.hall_hard_inductive weak
  exact bicolour_of_transversal face r hi hr expand

end W868.HyperforestEscape

#print axioms W868.HyperforestEscape.exits_exist
#print axioms W868.HyperforestEscape.bicolour_of_transversal
#print axioms W868.HyperforestEscape.bicolour_of_strict_hall

namespace W868.TriangleParity
variable {T E : Type*} [DecidableEq T] [DecidableEq E]

def hit (face : T → Finset E) (a : Finset T) (e : E) : ZMod 2 :=
  ((a.filter (fun i => e ∈ face i)).card : ZMod 2)

theorem hit_injective (face : T → Finset E)
    (ind : ∀ s : Finset T, (∀ e, Even ((s.filter (fun i => e ∈ face i)).card)) → s = ∅) :
    Function.Injective (hit face) := by
  classical
  intro a b eq
  let d := (a \ b) ∪ (b \ a)
  have hd : d = ∅ := by
    apply ind
    intro e
    let A := a.filter (fun i => e ∈ face i)
    let B := b.filter (fun i => e ∈ face i)
    have ab : (A.card : ZMod 2) = (B.card : ZMod 2) := congrFun eq e
    have same : Even A.card ↔ Even B.card := by
      rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, ab]
    have fil : d.filter (fun i => e ∈ face i) = (A \ B) ∪ (B \ A) := by
      ext i
      simp only [d,A,B,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff]
      tauto
    have dis : Disjoint (A \ B) (B \ A) := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hi').1
    have hA := Finset.card_sdiff_add_card_inter A B
    have hB := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at hB
    rw [fil, Finset.card_union_of_disjoint dis]
    simp only [Nat.even_iff] at same ⊢
    omega
  ext i
  have hh : i ∉ d := by simp [hd]
  simp only [d,Finset.mem_union,Finset.mem_sdiff] at hh
  tauto

omit [DecidableEq T] in
theorem weighted_zero (face : T → Finset E) (w : E → ZMod 2)
    (flat : ∀ i, ∑ e ∈ face i, w e = 0)
    (p : Finset T) (U : Finset E) (sub : ∀ i ∈ p, face i ⊆ U) :
    ∑ e ∈ U, hit face p e * w e = 0 := by
  classical
  calc
    _ = ∑ e ∈ U, ∑ i ∈ p, if e ∈ face i then w e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hit, ← Finset.sum_boole (fun i => e ∈ face i) p, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : e ∈ face i <;> simp [h]
    _ = ∑ i ∈ p, ∑ e ∈ U, if e ∈ face i then w e else 0 := Finset.sum_comm
    _ = ∑ i ∈ p, ∑ e ∈ face i, w e := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      have keep : U.filter (fun e => e ∈ face i) = face i := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun he => ⟨sub i hi he, he⟩⟩
      rw [keep]
    _ = 0 := Finset.sum_eq_zero (fun i _ => flat i)

theorem strict_hall (face : T → Finset E)
    (inh : ∀ i, (face i).Nonempty)
    (ind : ∀ s : Finset T, (∀ e, Even ((s.filter (fun i => e ∈ face i)).card)) → s = ∅)
    (separate : ∀ i : T, ∀ e ∈ face i, ∃ w : E → ZMod 2, w e ≠ 0 ∧ ∀ i, ∑ y ∈ face i, w y = 0)
    (s : Finset T) (hs : s.Nonempty) : s.card < (s.biUnion face).card := by
  classical
  let U := s.biUnion face
  obtain ⟨a,ha⟩ := hs
  obtain ⟨e,he⟩ := inh a
  have heU : e ∈ U := Finset.mem_biUnion.mpr ⟨a,ha,he⟩
  obtain ⟨w,hw,hface⟩ := separate a e he
  let code (p : ↥s.powerset) (y : ↥U) := hit face p.val y.val
  have subset (p : ↥s.powerset) {i} (hi : i ∈ p.val) : i ∈ s :=
    Finset.mem_powerset.mp p.property hi
  have outside (p : ↥s.powerset) {x} (hx : x ∉ U) : hit face p.val x = 0 := by
    have z : p.val.filter (fun i => x ∈ face i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hp, hf⟩ := Finset.mem_filter.mp hi
      exact hx (Finset.mem_biUnion.mpr ⟨i,subset p hp,hf⟩)
    simp [hit,z]
  have inj : Function.Injective code := by
    intro p q eq
    apply Subtype.ext
    apply hit_injective face ind
    funext x
    by_cases hx : x ∈ U
    · exact congrFun eq ⟨x,hx⟩
    · rw [outside p hx,outside q hx]
  let point (y : ↥U) : ZMod 2 := if y.val = e then 1 else 0
  have miss : ¬ Function.Surjective code := by
    intro onto
    obtain ⟨p, ep⟩ := onto point
    have z := weighted_zero face w hface p.val U (fun i hi x hx =>
      Finset.mem_biUnion.mpr ⟨i,subset p hi,hx⟩)
    have val (x) (hx : x ∈ U) : hit face p.val x = if x = e then 1 else 0 :=
      congrFun ep ⟨x,hx⟩
    have tot : ∑ x ∈ U, hit face p.val x * w x = w e := by
      calc
        _ = ∑ x ∈ U, if x = e then w e else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [val x hx]
          by_cases h : x = e <;> simp [h]
        _ = w e := by simp [heU]
    exact hw (tot.symm.trans z)
  have card := Fintype.card_lt_of_injective_not_surjective code inj miss
  have powlt : 2 ^ s.card < 2 ^ U.card := by simpa using card
  by_contra h
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h))) powlt

#print axioms W868.TriangleParity.hit_injective
#print axioms W868.TriangleParity.weighted_zero
#print axioms W868.TriangleParity.strict_hall
end W868.TriangleParity

namespace W868.TriangleCycle

open Filter

variable {F E K : Type*}

def Split (face : F → Finset E) (b : E → K) (t : F) : Prop :=
  ∃ x ∈ face t, ∃ y ∈ face t, b x ≠ b y

def Mono (face : F → Finset E) (c : E → K) (k : K) (t : F) : Prop :=
  ∀ x ∈ face t, c x = k

/-- Finitely satisfiable pointwise requirements on finite faces glue to one
global two-colouring. No finiteness assumption on F or E is needed. -/
theorem compact_two (face : F → Finset E) (P : F → Prop)
    (finiteOK : ∀ s : Finset F, ∃ b : E → Fin 2,
      ∀ t ∈ s, P t → Split face b t) :
    ∃ b : E → Fin 2, ∀ t, P t → Split face b t := by
  classical
  choose d hd using finiteOK
  let U := Ultrafilter.of (atTop : Filter (Finset F))
  have hit (t : F) : ∀ᶠ s : Finset F in U, t ∈ s :=
    Ultrafilter.of_le _ (Filter.eventually_finset_mem_atTop t)
  have stabilizes (x : E) : ∃ a : Fin 2, ∀ᶠ s : Finset F in U, d s x = a := by
    apply (Ultrafilter.eventually_exists_iff (f := U)).mp
    exact Filter.Eventually.of_forall fun s => ⟨d s x, rfl⟩
  choose a ha using stabilizes
  have synchronizes (u : Finset E) :
      ∀ᶠ s : Finset F in U, ∀ x ∈ u, d s x = a x := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert x u _ ih =>
      apply ((ha x).and ih).mono
      intro s both y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact both.1
      · exact both.2 y hy
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨s, mem, eq⟩ := ((hit t).and (synchronizes (face t))).exists
  obtain ⟨x, hx, y, hy, hxy⟩ := hd s t mem ht
  exact ⟨x, hx, y, hy, fun h => hxy ((eq x hx).trans (h.trans (eq y hy).symm))⟩

/-- The abstract finite-colour premise for a finite family with no circuit.
Instantiating it by a finite graph theorem leaves no compactness premise. -/
def FiniteCircuitSplitting (face : F → Finset E) (circuit : Finset F → Prop) : Prop :=
  ∀ s : Finset F, (∀ u ⊆ s, ¬ circuit u) →
    ∃ b : E → Fin 2, ∀ t ∈ s, Split face b t

/-- If circuits cannot be monochromatic in some given countable colouring,
a two-colour refinement of each original colour eliminates all mono faces. -/
theorem recolour_iff (face : F → Finset E) (circuit : Finset F → Prop)
    (nonempty : ∀ s, circuit s → s.Nonempty)
    (finiteOK : FiniteCircuitSplitting face circuit) :
    (∀ c : E → ℕ, ∃ t k, Mono face c k t) ↔
      ∀ c : E → ℕ, ∃ s : Finset F, ∃ k, circuit s ∧ ∀ t ∈ s, Mono face c k t := by
  classical
  constructor
  · intro ramsey c
    by_contra noCycle
    have layer (k : ℕ) : ∃ b : E → Fin 2, ∀ t, Mono face c k t → Split face b t := by
      apply compact_two face (Mono face c k)
      intro s
      let v := s.filter (Mono face c k)
      have absent : ∀ u ⊆ v, ¬ circuit u := by
        intro u sub cu
        exact noCycle ⟨u, k, cu, fun t ht => (Finset.mem_filter.mp (sub ht)).2⟩
      obtain ⟨b, hb⟩ := finiteOK v absent
      exact ⟨b, fun t ht mono => hb t (Finset.mem_filter.mpr ⟨ht, mono⟩)⟩
    choose b hb using layer
    let d : E → ℕ := fun e => Nat.pair (c e) (b (c e) e).val
    obtain ⟨t, l, constOn⟩ := ramsey d
    have pairEq (x : E) (hx : x ∈ face t) :
        (c x, (b (c x) x).val) = Nat.unpair l := by
      simpa only [d, Nat.unpair_pair] using congrArg Nat.unpair (constOn x hx)
    have firstColor (x : E) (hx : x ∈ face t) : c x = l.unpair.1 :=
      congrArg Prod.fst (pairEq x hx)
    have secondColor (x : E) (hx : x ∈ face t) : (b l.unpair.1 x).val = l.unpair.2 := by
      have e := congrArg Prod.snd (pairEq x hx)
      change (b (c x) x).val = l.unpair.2 at e
      simpa only [firstColor x hx] using e
    obtain ⟨x, hx, y, hy, diff⟩ := hb l.unpair.1 t firstColor
    exact diff (Fin.ext ((secondColor x hx).trans (secondColor y hy).symm))
  · intro cycles c
    obtain ⟨s, k, cs, mono⟩ := cycles c
    obtain ⟨t, ht⟩ := nonempty s cs
    exact ⟨t, k, mono t ht⟩

def Closed [DecidableEq E] (face : F → Finset E) (s : Finset F) : Prop :=
  s.Nonempty ∧ ∀ e : E, Even ((s.filter fun t => e ∈ face t).card)

/-- Specialization to exactly the nonempty finite even-incidence families.
The hypothesis is purely a finite bicolourability statement. -/
theorem countable_iff_closed [DecidableEq E] (face : F → Finset E)
    (finiteOK : ∀ s : Finset F,
      (∀ u ⊆ s, (∀ e : E, Even ((u.filter fun t => e ∈ face t).card)) → u = ∅) →
      ∃ b : E → Fin 2, ∀ t ∈ s, Split face b t) :
    (∀ c : E → ℕ, ∃ t k, Mono face c k t) ↔
      ∀ c : E → ℕ, ∃ s : Finset F, ∃ k, Closed face s ∧ ∀ t ∈ s, Mono face c k t := by
  apply recolour_iff face (Closed face) (fun _ h => h.1)
  intro s absent
  apply finiteOK s
  intro u sub even
  by_contra hn
  exact absent u sub ⟨u.eq_empty_or_nonempty.resolve_left hn, even⟩

end W868.TriangleCycle

#print axioms W868.TriangleCycle.compact_two
#print axioms W868.TriangleCycle.recolour_iff
#print axioms W868.TriangleCycle.countable_iff_closed

namespace W868.TriangleCycleGraph

open W868.TracePrecolouring

variable {V : Type*} [LinearOrder V]

/-- An increasing triple gives one representative for each graph triangle. -/
structure Triangle (G : SimpleGraph V) where
  a : V
  b : V
  c : V
  ab : a < b
  bc : b < c
  A : G.Adj a b
  B : G.Adj a c
  C : G.Adj b c

def edges {G : SimpleGraph V} (t : Triangle G) : Finset (V × V) :=
  {(t.a,t.b), (t.a,t.c), (t.b,t.c)}

theorem edges_nonempty {G : SimpleGraph V} (t : Triangle G) : (edges t).Nonempty :=
  ⟨(t.a,t.b), by simp [edges]⟩

/-- Every triangle has even incidence at an arbitrary vertex. -/
def incidence (v : V) (e : V × V) : ZMod 2 :=
  if e.1 = v ∨ e.2 = v then 1 else 0

theorem even_at_vertex {G : SimpleGraph V} (t : Triangle G) (v : V) :
    ∑ e ∈ edges t, incidence v e = 0 := by
  have ab := t.ab.ne
  have bc := t.bc.ne
  have ac := (t.ab.trans t.bc).ne
  have h₁ : (t.a,t.b) ∉ ({(t.a,t.c),(t.b,t.c)} : Finset (V × V)) := by simp [ab,bc]
  have h₂ : (t.a,t.c) ∉ ({(t.b,t.c)} : Finset (V × V)) := by simp [ab]
  rw [edges, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
  by_cases av : t.a = v <;> by_cases bv : t.b = v <;> by_cases cv : t.c = v <;>
    simp_all [incidence] <;> decide

/-- The endpoint parity functional vanishes on every face and detects each actual edge. -/
theorem separate_edge {G : SimpleGraph V} (t : Triangle G) (e : V × V) (_ : e ∈ edges t) :
    ∃ w : V × V → ZMod 2, w e ≠ 0 ∧ ∀ q : Triangle G, ∑ y ∈ edges q, w y = 0 := by
  exact ⟨incidence e.1, by simp [incidence], fun q => even_at_vertex q e.1⟩

/-- Uncoverability can be tested on unoriented graph edges represented by increasing
pairs. Every colouring of these pairs then has a monochromatic increasing triangle. -/
theorem uncovered_iff (G : SimpleGraph V) :
    ¬ Covered G ↔ ∀ f : V × V → ℕ, ∃ t : Triangle G, ∃ n, ∀ e ∈ edges t, f e = n := by
  classical
  constructor
  · intro uncovered f
    by_contra none
    let col (x y : V) := f (min x y,max x y)
    have sym (x y : V) : col x y = col y x := by simp only [col,min_comm x y,max_comm x y]
    apply uncovered
    refine ⟨col,sym,?_⟩
    intro x y z n xy xz yz p q s
    have inc {a b c : V} (ab : a < b) (bc : b < c) (A : G.Adj a b)
        (B : G.Adj a c) (C : G.Adj b c) (u : col a b = n) (v : col a c = n)
        (w : col b c = n) : False := by
      let t : Triangle G := ⟨a,b,c,ab,bc,A,B,C⟩
      apply none
      refine ⟨t,n,?_⟩
      intro e he
      simp only [edges,t,Finset.mem_insert,Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · simpa [col,min_eq_left ab.le,max_eq_right ab.le] using u
      · simpa [col,min_eq_left (ab.trans bc).le,max_eq_right (ab.trans bc).le] using v
      · simpa [col,min_eq_left bc.le,max_eq_right bc.le] using w
    have p' := (sym y x).trans p
    have q' := (sym z x).trans q
    have s' := (sym z y).trans s
    rcases lt_or_gt_of_ne xy.ne with a|a <;> rcases lt_or_gt_of_ne xz.ne with b|b <;>
      rcases lt_or_gt_of_ne yz.ne with c|c <;> first
      | exact inc a c xy xz yz p q s
      | exact inc b c xz xy yz.symm q p s'
      | exact inc a b xy.symm yz xz p' s q
      | exact inc c b yz xy.symm xz.symm s p' q'
      | exact inc b a xz.symm yz.symm xy q' s' p
      | exact inc c a yz.symm xz.symm xy.symm s' q' p'
  · rintro all ⟨col,good⟩
    obtain ⟨t,n,mono⟩ := all (fun e => col e.1 e.2)
    exact good.noTri _ _ _ n t.A t.B t.C (mono (t.a,t.b) (by simp [edges]))
      (mono (t.a,t.c) (by simp [edges])) (mono (t.b,t.c) (by simp [edges]))


/-- A finite acyclic triangle family inherits the strict Hall inequality on
each of its subfamilies and hence admits a single splitting two-colouring. -/
theorem finite_split (G : SimpleGraph V) (s : Finset (Triangle G))
    (indep : ∀ u ⊆ s, (∀ e : V × V, Even ((u.filter fun t => e ∈ edges t).card)) → u = ∅) :
    ∃ b : V × V → Fin 2, ∀ t ∈ s, W868.TriangleCycle.Split edges b t := by
  classical
  let face (i : ↥s) := edges i.val
  let emb : (↥s) ↪ Triangle G := ⟨Subtype.val,Subtype.val_injective⟩
  have independent (a : Finset (↥s))
      (even : ∀ e, Even ((a.filter fun i => e ∈ face i).card)) : a = ∅ := by
    have sub : a.map emb ⊆ s := by
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
      exact i.property
    have filter_eq (e : V × V) :
        (a.map emb).filter (fun t => e ∈ edges t) = (a.filter fun i => e ∈ face i).map emb := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_map]
      constructor
      · rintro ⟨⟨i,hi,rfl⟩,he⟩
        exact ⟨i,⟨hi,he⟩,rfl⟩
      · rintro ⟨i,⟨hi,he⟩,rfl⟩
        exact ⟨⟨i,hi,rfl⟩,he⟩
    have zero := indep (a.map emb) sub (fun e => by simpa only [filter_eq,Finset.card_map] using even e)
    exact Finset.map_eq_empty.mp zero
  have separate (i : ↥s) (e : V × V) (he : e ∈ face i) :
      ∃ w : V × V → ZMod 2, w e ≠ 0 ∧ ∀ j : ↥s, ∑ y ∈ face j, w y = 0 := by
    obtain ⟨w,nonzero,flat⟩ := separate_edge i.val e he
    exact ⟨w,nonzero,fun j => flat j.val⟩
  obtain ⟨b,hb⟩ := W868.HyperforestEscape.bicolour_of_strict_hall face
    (W868.TriangleParity.strict_hall face (fun i => edges_nonempty i.val) independent separate)
  exact ⟨b,fun t ht => hb ⟨t,ht⟩⟩

/-- In any graph, failure of the official countable cover is exactly the
Ramsey property for the full edge support of a finite triangle 2-cycle. -/
theorem official_uncovered_iff_closed (G : SimpleGraph V) :
    ¬ Erdos595.IsCountableUnionOfTriangleFree G ↔
      ∀ f : V × V → ℕ, ∃ s : Finset (Triangle G), ∃ k,
        W868.TriangleCycle.Closed edges s ∧ ∀ t ∈ s, W868.TriangleCycle.Mono edges f k t := by
  rw [← W868.OnlineHistories.covers_iff G]
  exact (uncovered_iff G).trans (W868.TriangleCycle.countable_iff_closed edges (finite_split G))

/-- The original existence problem is equivalent, universe for universe, to
requiring an entire monochromatic finite triangular 2-cycle in every colouring. -/
theorem original_iff_closed_cycles.{u} :
    (∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree G) ↔
    ∃ (V : Type u) (_ : Infinite V) (o : LinearOrder V) (G : SimpleGraph V),
      letI : LinearOrder V := o
      G.CliqueFree 4 ∧ ∀ f : V × V → ℕ, ∃ s : Finset (Triangle G), ∃ k,
        W868.TriangleCycle.Closed edges s ∧ ∀ t ∈ s, W868.TriangleCycle.Mono edges f k t := by
  constructor
  · rintro ⟨V,inf,G,free,no⟩
    let o : LinearOrder V := IsWellOrder.linearOrder (WellOrderingRel : V → V → Prop)
    exact ⟨V,inf,o,G,free,(official_uncovered_iff_closed G).1 no⟩
  · rintro ⟨V,inf,o,G,free,cycles⟩
    let _ : LinearOrder V := o
    exact ⟨V,inf,G,free,(official_uncovered_iff_closed G).2 cycles⟩

end W868.TriangleCycleGraph

#print axioms W868.TriangleCycleGraph.edges_nonempty
#print axioms W868.TriangleCycleGraph.even_at_vertex
#print axioms W868.TriangleCycleGraph.separate_edge
#print axioms W868.TriangleCycleGraph.uncovered_iff
#print axioms W868.TriangleCycleGraph.finite_split
#print axioms W868.TriangleCycleGraph.official_uncovered_iff_closed
#print axioms W868.TriangleCycleGraph.original_iff_closed_cycles
