import Mathlib
set_option autoImplicit false
set_option warningAsError true
namespace Erdos595
def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i
end Erdos595


namespace W868.OddSupport

open SimpleGraph Finset

/-- An edge record fixes the two finite tables of labels and the local index pairs
of common coordinates. The enumeration of each support can be chosen independently. -/
private abbrev Table := Finset (ℕ × ℕ)
private abbrev Record := ℕ × ℕ × Table × Table × Table

private noncomputable def positions {X I : Type*} (s : X → Finset I) (x : X) (i : I) : ℕ := by
  classical
  exact if hi : i ∈ s x then ((Fintype.equivFin ↥(s x)) ⟨i,hi⟩).val else 0

private theorem pos_inj {X I : Type*} (s : X → Finset I) (x : X) {i j : I}
    (hi : i ∈ s x) (hj : j ∈ s x) (eq : positions s x i = positions s x j) : i=j := by
  classical
  unfold positions at eq
  simp [hi,hj] at eq
  exact congrArg Subtype.val ((Fintype.equivFin ↥(s x)).injective (Fin.ext eq))

/-- Any graph on finitely supported, countably labelled records has a countable
triangle-free edge cover when equal-sized supports agreeing on their intersection
cannot be adjacent. -/
theorem cover_of_incompatible_overlap {X I : Type*} [LinearOrder X] (G : SimpleGraph X)
    (s : X → Finset I) (label : X → I → ℕ)
    (incompatible : ∀ x y, G.Adj x y → (s x).card = (s y).card →
      (∀ i ∈ s x, i ∈ s y → label x i = label y i) → False) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let idx := positions s
  let table (x : X) : Table := (s x).image (fun i => (idx x i,label x i))
  let overlap (x y : X) : Table := ((s x) ∩ (s y)).image (fun i => (idx x i,idx y i))
  let record (x y : X) : Record := ((s x).card,(s y).card,table x,table y,overlap x y)
  let paint (x y : X) := Encodable.encode (record (min x y) (max x y))
  let H (n : ℕ) : SimpleGraph X := {
    Adj x y := G.Adj x y ∧ paint x y = n
    symm := ⟨by intro x y h; exact ⟨h.1.symm, by simpa only [paint,min_comm y x,max_comm y x] using h.2⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro n t ht
    have impossible {x y z : X} (xy : x < y) (yz : y < z)
        (exy : (H n).Adj x y) (exz : (H n).Adj x z) (eyz : (H n).Adj y z) : False := by
      have colour {u v : X} (uv : u < v) (e : (H n).Adj u v) : Encodable.encode (record u v) = n := by
        simpa only [paint,min_eq_left uv.le,max_eq_right uv.le] using e.2
      have r₁ := Encodable.encode_injective ((colour xy exy).trans (colour (xy.trans yz) exz).symm)
      have r₂ := Encodable.encode_injective ((colour xy exy).trans (colour yz eyz).symm)
      have lengths : (s x).card = (s y).card := congrArg Prod.fst r₂
      have tables : table x = table y := congrArg (fun r : Record => r.2.2.1) r₂
      have o₁ : overlap x y = overlap x z := congrArg (fun r : Record => r.2.2.2.2) r₁
      have o₂ : overlap x y = overlap y z := congrArg (fun r : Record => r.2.2.2.2) r₂
      apply incompatible x y exy.1 lengths
      intro i ix iy
      have entry : (idx x i,idx y i) ∈ overlap x y := mem_image.mpr ⟨i,mem_inter.mpr ⟨ix,iy⟩,rfl⟩
      obtain ⟨j,hj,pj⟩ := mem_image.mp (o₁ ▸ entry : _ ∈ overlap x z)
      obtain ⟨k,hk,pk⟩ := mem_image.mp (o₂ ▸ entry : _ ∈ overlap y z)
      have ji : j=i := pos_inj s x (mem_inter.mp hj).1 ix (congrArg Prod.fst pj)
      subst j
      have ki : k=i := pos_inj s z (mem_inter.mp hk).2 (mem_inter.mp hj).2
        ((congrArg Prod.snd pk).trans (congrArg Prod.snd pj).symm)
      subst k
      have atX : (idx x i,label x i) ∈ table x := mem_image.mpr ⟨i,ix,rfl⟩
      obtain ⟨j,jy,eq⟩ := mem_image.mp (tables ▸ atX : _ ∈ table y)
      have ji : j=i := pos_inj s y jy iy ((congrArg Prod.fst eq).trans (congrArg Prod.fst pk).symm)
      subst j
      exact (congrArg Prod.snd eq).symm
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    rcases lt_or_gt_of_ne xy.1.ne with a | a
    · rcases lt_or_gt_of_ne yz.1.ne with b | b
      · exact impossible a b xy xz yz
      · rcases lt_or_gt_of_ne xz.1.ne with c | c
        · exact impossible c b xz xy yz.symm
        · exact impossible c a xz.symm yz.symm xy
    · rcases lt_or_gt_of_ne xz.1.ne with c | c
      · exact impossible a c xy.symm yz xz
      · rcases lt_or_gt_of_ne yz.1.ne with b | b
        · exact impossible b c yz xy.symm xz.symm
        · exact impossible b a yz.symm xz.symm xy.symm
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro h
      exact ⟨paint x y,h,rfl⟩
    · rintro ⟨n,h⟩
      exact h.1


/-- With arbitrary basis cardinality and any countable additive group of
coefficients, odd support cardinality on every edge gives a countable cover. -/
theorem cover_of_odd_difference {X I D : Type*} [AddGroup D] [Countable D]
    (G : SimpleGraph X) (f : X → I →₀ D)
    (odd : ∀ x y, G.Adj x y → Odd ((f x - f y).support.card)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let _ : LinearOrder X := IsWellOrder.linearOrder (WellOrderingRel : X → X → Prop)
  let _ := Encodable.ofCountable D
  apply cover_of_incompatible_overlap G (fun x => (f x).support) (fun x i => Encodable.encode (f x i))
  intro x y xy same agree
  let A := (f x).support
  let B := (f y).support
  have k (i : I) (ix : i ∈ A) (iy : i ∈ B) : f x i = f y i :=
    Encodable.encode_injective (agree i ix iy)
  have support : (f x-f y).support = (A \ B) ∪ (B \ A) := by
    ext i
    by_cases ix : i ∈ A
    · by_cases iy : i ∈ B
      · simp [Finsupp.mem_support_iff,Finsupp.sub_apply,k i ix iy,Finset.mem_sdiff,ix,iy]
      · have vx := Finsupp.mem_support_iff.mp ix
        have vy : f y i = 0 := not_ne_iff.mp (fun ne => iy (Finsupp.mem_support_iff.mpr ne))
        simp [Finsupp.mem_support_iff,Finsupp.sub_apply,vy,vx,Finset.mem_sdiff,ix,iy]
    · have vx : f x i = 0 := not_ne_iff.mp (fun ne => ix (Finsupp.mem_support_iff.mpr ne))
      by_cases iy : i ∈ B
      · have vy := Finsupp.mem_support_iff.mp iy
        simp [Finsupp.mem_support_iff,Finsupp.sub_apply,vx,vy,Finset.mem_sdiff,ix,iy]
      · have vy : f y i = 0 := not_ne_iff.mp (fun ne => iy (Finsupp.mem_support_iff.mpr ne))
        simp [Finsupp.mem_support_iff,Finsupp.sub_apply,vx,vy,Finset.mem_sdiff,ix,iy]
  have dis : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1)
  have h₁ := Finset.card_sdiff_add_card_inter A B
  have h₂ := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h₂
  change A.card = B.card at same
  obtain ⟨n,h⟩ := odd x y xy
  rw [support,Finset.card_union_of_disjoint dis] at h
  omega

end W868.OddSupport

#print axioms W868.OddSupport.cover_of_incompatible_overlap

#print axioms W868.OddSupport.cover_of_odd_difference


namespace W868.CompactCorner

open Set

/-- At a suitable idempotent, every element sandwiched by that idempotent has
a two-sided inverse inside the same corner. Only right translations need be continuous. -/
theorem exists_local_inverses {M : Type*} [Semigroup M] [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [Nonempty M] (ct : ∀ a : M, Continuous (· * a)) :
    ∃ e : M, e * e = e ∧ ∀ a : M, ∃ b : M,
      e * b = b ∧ b * e = b ∧ b * a * e = e ∧ e * a * b = e := by
  let ideals : Set (Set M) := {L | IsClosed L ∧ L.Nonempty ∧ ∀ a x, x ∈ L → a*x ∈ L}
  have minimal : ∃ L, Minimal (· ∈ ideals) L := by
    apply zorn_superset
    intro chain sub ordered
    refine ⟨⋂₀ chain, ⟨isClosed_sInter (fun t ht => (sub ht).1), ?_, ?_⟩,
      fun _ ht => sInter_subset_of_mem ht⟩
    · obtain rfl | nonempty := chain.eq_empty_or_nonempty
      · simpa only [sInter_empty] using (univ_nonempty : (univ : Set M).Nonempty)
      let _ : Nonempty chain := nonempty.coe_sort
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (by
          intro x hx y hy
          rcases eq_or_ne x y with rfl | ne
          · exact ⟨x,hx,Subset.rfl,Subset.rfl⟩
          · rcases ordered hx hy ne with h | h
            · exact ⟨x,hx,Subset.rfl,h⟩
            · exact ⟨y,hy,h,Subset.rfl⟩) (fun _ ht => (sub ht).2.1)
        (fun _ ht => (sub ht).1.isCompact) (fun _ ht => (sub ht).1)
    · intro a x hx t ht
      exact (sub ht).2.2 a x (hx t ht)
  obtain ⟨L,minL⟩ := minimal
  obtain ⟨closed,nonempty,mul_mem⟩ := minL.prop
  have all (v : M) (hv : v ∈ L) : (fun t : M => t*v) '' L = L := by
    apply minL.eq_of_subset
    · refine ⟨(ct v).isClosedMap _ closed,nonempty.image _,?_⟩
      rintro a _ ⟨x,hx,rfl⟩
      exact ⟨a*x,mul_mem a x hx,mul_assoc a x v⟩
    · rintro _ ⟨x,_,rfl⟩
      exact mul_mem x v hv
  obtain ⟨e,he,idempotent⟩ := exists_idempotent_in_compact_subsemigroup ct L nonempty
    closed.isCompact (fun a _ x hx => mul_mem a x hx)
  have right (v : M) (hv : v ∈ L) : v*e = v := by
    rw [← all e he] at hv
    obtain ⟨t,_,rfl⟩ := hv
    rw [mul_assoc,idempotent]
  refine ⟨e,idempotent,?_⟩
  intro a
  let v := e*a*e
  have hv : v ∈ L := mul_mem (e*a) e he
  have ev : e*v = v := by simp only [v,← mul_assoc,idempotent]
  have preimage (t : M) (ht : t ∈ L) : ∃ q ∈ L, q*t=e := by
    have mem : e ∈ (fun q : M => q*t) '' L := (all t ht).symm ▸ he
    exact mem
  obtain ⟨q,hq,qv⟩ := preimage v hv
  let b := e*q
  have hb : b ∈ L := mul_mem e q hq
  have eb : e*b = b := by rw [show b=e*q from rfl,← mul_assoc,idempotent]
  have bv : b*v = e := by rw [show b=e*q from rfl,mul_assoc,qv,idempotent]
  obtain ⟨c,hc,cb⟩ := preimage b hb
  have cv : c=v := calc
    c = c*e := (right c hc).symm
    _ = c*(b*v) := by rw [bv]
    _ = (c*b)*v := (mul_assoc _ _ _).symm
    _ = v := by rw [cb,ev]
  have vb : v*b=e := cv ▸ cb
  refine ⟨b,eb,right b hb,?_,?_⟩
  · change b*(e*a*e)=e at bv
    simpa only [← mul_assoc,right b hb] using bv
  · change (e*a*e)*b=e at vb
    simpa only [mul_assoc,eb] using vb

end W868.CompactCorner

#print axioms W868.CompactCorner.exists_local_inverses


namespace W868.FiveWordRamsey

universe u

open Filter
attribute [local instance] Ultrafilter.semigroup

structure Gaps (M : Type*) where
  g0 : M
  g1 : M
  g2 : M
  g3 : M
  g4 : M
  g5 : M
  g6 : M
  g7 : M

abbrev Colouring (M K : Type*) := M → M → M → M → M → M → K

def leftEdge {M K : Type*} [Semigroup M] (C : Colouring M K) (a b : M) (g : Gaps M) : K :=
  C g.g0 g.g1 g.g2 g.g3 g.g4 (g.g5*a*g.g6*b*g.g7)

def rightEdge {M K : Type*} [Semigroup M] (C : Colouring M K) (a b : M) (g : Gaps M) : K :=
  C (g.g0*a*g.g1*b*g.g2) g.g3 g.g4 g.g5 g.g6 g.g7

def longEdge {M K : Type*} [Semigroup M] (C : Colouring M K) (a b : M) (g : Gaps M) : K :=
  C g.g0 g.g1 (g.g2*a*g.g3) (g.g4*b*g.g5) g.g6 g.g7

private def good {M K : Type*} (C : Colouring M K) (k : K)
    (p0 p1 p2 p3 p4 p5 : Ultrafilter M) : Prop :=
  ∀ᶠ t0 in p0, ∀ᶠ t1 in p1, ∀ᶠ t2 in p2, ∀ᶠ t3 in p3, ∀ᶠ t4 in p4, ∀ᶠ t5 in p5,
    C t0 t1 t2 t3 t4 t5 = k

/-- Consecutive-gap pushforward, with the full ordered Fubini product. The
hypotheses are precisely the four products supplied by a minimal corner. -/
theorem finite_gap_of_products {M K : Type u} [Semigroup M] [Finite K]
    (a b : M) (C : Colouring M K) (e A B : Ultrafilter M)
    (hl : A * pure a * B * pure b * e = e)
    (hr : e * pure a * A * pure b * B = e)
    (hm : B * pure a * A = B) (hn : B * pure b * A = A) :
    ∃ g : Gaps M, leftEdge C a b g = rightEdge C a b g ∧
      rightEdge C a b g = longEdge C a b g := by
  let palette : Ultrafilter K := C <$> e <*> A <*> B <*> A <*> B <*> e
  obtain ⟨k,hk⟩ := Ultrafilter.eq_pure_of_finite palette
  have hgood : good C k e A B A B e := by
    change ∀ᶠ z in (palette : Filter K), z = k
    rw [hk]
    exact rfl
  let master : Ultrafilter (Gaps M) := Gaps.mk <$> e <*> A <*> B <*> A <*> B <*> A <*> B <*> e
  have hL : ∀ᶠ g in master, leftEdge C a b g = k := by
    change good C k e A B A B (A * pure a * B * pure b * e)
    simpa only [hl] using hgood
  have hR : ∀ᶠ g in master, rightEdge C a b g = k := by
    change good C k (e * pure a * A * pure b * B) A B A B e
    simpa only [hr] using hgood
  have hW : ∀ᶠ g in master, longEdge C a b g = k := by
    change good C k e A (B * pure a * A) (B * pure b * A) B e
    simpa only [hm,hn] using hgood
  obtain ⟨g,hg₁,hg₂,hg₃⟩ := (hL.and (hR.and hW)).exists
  exact ⟨g,hg₁.trans hg₂.symm,hg₂.trans hg₃.symm⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.finite_gap_of_products


namespace W868.FiveWordRamsey

universe u

attribute [local instance] Ultrafilter.semigroup

/-- Every finite colouring of ordered six-tuples in a semigroup admits three
equally coloured factorizations of the seven-position triangle. -/
theorem finite_gap {M K : Type u} [Semigroup M] [Finite K]
    (a b : M) (C : Colouring M K) :
    ∃ g : Gaps M, leftEdge C a b g = rightEdge C a b g ∧
      rightEdge C a b g = longEdge C a b g := by
  let _ : Nonempty (Ultrafilter M) := ⟨pure a⟩
  obtain ⟨e, _, inv⟩ :=
    W868.CompactCorner.exists_local_inverses (@Ultrafilter.continuous_mul_left M _)
  obtain ⟨A, eA, _, Aa, aA⟩ := inv (pure a)
  obtain ⟨B, eB, Be, Bb, bB⟩ := inv (pure b)
  apply finite_gap_of_products a b C e A B
  · calc
      A * pure a * B * pure b * e = (A * pure a * e) * B * pure b * e := by
        rw [mul_assoc (A * pure a) e B, eB]
      _ = e := by rw [Aa,eB,Bb]
  · rw [aA,bB]
  · calc
      B * pure a * A = B * (e * pure a * A) := by rw [← mul_assoc,← mul_assoc,Be]
      _ = B := by rw [aA,Be]
  · calc
      B * pure b * A = (B * pure b * e) * A := by rw [mul_assoc (B * pure b) e A,eA]
      _ = A := by rw [Bb,eA]

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.finite_gap


namespace W868.FiveWordRamsey

abbrev Word := FreeMonoid (Fin 3)

private def t (i : Fin 3) : Word := FreeMonoid.of i

def start (u v w x y z : Word) : Word :=
  u * t 2 * v * t 1 * w * t 0 * x * t 0 * y * t 2 * z

def finish (u v w x y z : Word) : Word :=
  u * t 0 * v * t 2 * w * t 2 * x * t 1 * y * t 0 * z

/-- The ordered coordinate differences after equal coordinates are discarded. -/
def differences : List (Fin 3) → List (Fin 3) → List (Fin 3)
  | a :: xs, b :: ys => if a = b then differences xs ys else (b-a) :: differences xs ys
  | _, _ => []

private theorem skip_common (u x y : List (Fin 3)) :
    differences (u ++ x) (u ++ y) = differences x y := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [differences,ih]

private theorem differences_self (x : List (Fin 3)) : differences x x = [] := by
  simpa [differences] using skip_common x [] []

private theorem change_head (a b : Fin 3) (x y : List (Fin 3)) (h : a ≠ b) :
    differences (a::x) (b::y) = (b-a)::differences x y := by simp [differences,h]

/-- Increasing-coordinate (++−++) differences in one ternary coordinate space. -/
def Positive (x y : Word) : Prop :=
  (FreeMonoid.toList x).length = (FreeMonoid.toList y).length ∧
    differences (FreeMonoid.toList x) (FreeMonoid.toList y) = [1,1,2,1,1]

theorem template_positive (u v w x y z : Word) :
    Positive (start u v w x y z) (finish u v w x y z) := by
  constructor
  · simp only [start,finish,FreeMonoid.toList_mul,t,FreeMonoid.toList_of,
      List.length_append,List.length_cons,List.length_nil]
  · simp +decide [start,finish,t,List.append_assoc,skip_common,change_head,differences_self]

theorem positive_ne {x y : Word} (h : Positive x y) : x ≠ y := by
  rintro rfl
  have he := h.2
  rw [differences_self] at he
  contradiction

/-- Every finite edge colouring on finite ternary coordinate words yields a
monochromatic triangle in one dimension, with exactly the specified five
ordered differences on each positively oriented edge. -/
theorem finite_word_graph_ramsey {K : Type} [Finite K] (paint : Word → Word → K) :
    ∃ x y z : Word, Positive x y ∧ Positive y z ∧ Positive x z ∧
      paint x y = paint y z ∧ paint y z = paint x z := by
  let C : Colouring Word K := fun u v w x y z => paint (start u v w x y z) (finish u v w x y z)
  obtain ⟨g,hl,hr⟩ := finite_gap (t 0) (t 2) C
  let a := t 0
  let b := t 2
  let x := start g.g0 g.g1 g.g2 g.g3 g.g4 (g.g5*a*g.g6*b*g.g7)
  let y := finish g.g0 g.g1 g.g2 g.g3 g.g4 (g.g5*a*g.g6*b*g.g7)
  let z := finish (g.g0*a*g.g1*b*g.g2) g.g3 g.g4 g.g5 g.g6 g.g7
  have yr : y = start (g.g0*a*g.g1*b*g.g2) g.g3 g.g4 g.g5 g.g6 g.g7 := by
    simp only [y,start,finish,a,b,mul_assoc]
  have xl : x = start g.g0 g.g1 (g.g2*a*g.g3) (g.g4*b*g.g5) g.g6 g.g7 := by
    simp only [x,start,a,b,mul_assoc]
  have zl : z = finish g.g0 g.g1 (g.g2*a*g.g3) (g.g4*b*g.g5) g.g6 g.g7 := by
    simp only [z,finish,a,b,mul_assoc]
  refine ⟨x,y,z,template_positive _ _ _ _ _ _,?_,?_,?_,?_⟩
  · rw [yr]
    exact template_positive _ _ _ _ _ _
  · rw [xl,zl]
    exact template_positive _ _ _ _ _ _
  · change paint x y = paint (start _ _ _ _ _ _) z at hl
    exact hl.trans (congrArg (fun w => paint w z) yr.symm)
  · change paint (start _ _ _ _ _ _) z = paint (start _ _ _ _ _ _) (finish _ _ _ _ _ _) at hr
    exact (congrArg (fun w => paint w z) yr).trans
      (hr.trans (congrArg₂ paint xl.symm zl.symm))

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.template_positive
#print axioms W868.FiveWordRamsey.finite_word_graph_ramsey


namespace W868.FiveWordRamsey

/-- The direct sum of countably many copies of the ternary cyclic group. -/
abbrev Vertex := ℕ →₀ Fin 3

def initial (n : ℕ) (x : Vertex) : List (Fin 3) := List.ofFn (fun i : Fin n => x i)

/-- The finite-coordinate criterion for a positively oriented generator. Outside
the indicated initial segment the coordinates agree; within it, their nonzero
differences from left to right are exactly +1,+1,-1,+1,+1. -/
def PositiveVector (x y : Vertex) : Prop :=
  ∃ n : ℕ, (∀ i, n ≤ i → x i = y i) ∧
    differences (initial n x) (initial n y) = [1,1,2,1,1]

noncomputable def pad (w : Word) : Vertex :=
  Finsupp.onFinset (Finset.range (FreeMonoid.toList w).length)
    (fun i => if h : i < (FreeMonoid.toList w).length then (FreeMonoid.toList w)[i] else 0)
    (by
      intro i nonzero
      by_cases h : i < (FreeMonoid.toList w).length
      · exact Finset.mem_range.mpr h
      · exact (nonzero (by simp [h])).elim)

private theorem initial_pad (w : Word) :
    initial (FreeMonoid.toList w).length (pad w) = FreeMonoid.toList w := by
  simp [initial,pad]

private theorem pad_beyond (w : Word) {i : ℕ} (hi : (FreeMonoid.toList w).length ≤ i) :
    pad w i = 0 := by
  simp [pad,Nat.not_lt.mpr hi]

theorem positive_pad {x y : Word} (xy : Positive x y) : PositiveVector (pad x) (pad y) := by
  obtain ⟨len,diff⟩ := xy
  refine ⟨(FreeMonoid.toList x).length,?_,?_⟩
  · intro i hi
    rw [pad_beyond x hi,pad_beyond y (len ▸ hi)]
  · rw [initial_pad,show initial (FreeMonoid.toList x).length (pad y) = FreeMonoid.toList y by
          rw [len,initial_pad]]
    exact diff

theorem positiveVector_irrefl (x : Vertex) : ¬ PositiveVector x x := by
  rintro ⟨n,_,h⟩
  have same (l : List (Fin 3)) : differences l l = [] := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [differences,ih]
  rw [same] at h
  contradiction

/-- Every finite edge palette forces a triangle in the (++−++) Cayley graph
on the countable ternary direct sum. The three orientations used are positive. -/
theorem finite_cayley_ramsey {K : Type} [Finite K] (paint : Vertex → Vertex → K) :
    ∃ x y z : Vertex, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      PositiveVector x y ∧ PositiveVector y z ∧ PositiveVector x z ∧
      paint x y = paint y z ∧ paint y z = paint x z := by
  obtain ⟨x,y,z,hxy,hyz,hxz,cxy,cyz⟩ :=
    finite_word_graph_ramsey (fun u v => paint (pad u) (pad v))
  have distinct {u v : Vertex} (h : PositiveVector u v) : u ≠ v := by
    rintro rfl
    exact positiveVector_irrefl u h
  exact ⟨pad x,pad y,pad z,distinct (positive_pad hxy),distinct (positive_pad hyz),
    distinct (positive_pad hxz),positive_pad hxy,positive_pad hyz,positive_pad hxz,cxy,cyz⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.finite_cayley_ramsey


namespace W868.FiveWordRamsey

/-- Undirected Cayley adjacency for the two signed orientations of (++−++). -/
def graph : SimpleGraph Vertex where
  Adj x y := PositiveVector x y ∨ PositiveVector y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => h.elim (positiveVector_irrefl x) (positiveVector_irrefl x)⟩

private theorem difference_count (n : ℕ) (x y : Fin n → Fin 3) :
    (differences (List.ofFn x) (List.ofFn y)).length =
      ∑ i : Fin n, if x i ≠ y i then 1 else 0 := by
  induction n with
  | zero => simp [differences]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
    by_cases eq : x 0 = y 0 <;> simp [differences,eq,ih,Nat.add_comm]

theorem positive_support_card {x y : Vertex} (h : PositiveVector x y) :
    (x-y).support.card = 5 := by
  classical
  obtain ⟨n,beyond,word⟩ := h
  have support : (x-y).support = (Finset.range n).filter (fun i => x i ≠ y i) := by
    ext i
    by_cases lt : i < n
    · simp [Finsupp.mem_support_iff,Finsupp.sub_apply,lt,sub_eq_zero]
    · simp [Finsupp.mem_support_iff,Finsupp.sub_apply,lt,beyond i (Nat.le_of_not_gt lt)]
  have count := difference_count n (fun i => x i) (fun i => y i)
  change (differences (initial n x) (initial n y)).length = _ at count
  rw [word] at count
  rw [support,Finset.card_filter,← Fin.sum_univ_eq_sum_range]
  exact count.symm

theorem graph_countably_coverable : Erdos595.IsCountableUnionOfTriangleFree graph := by
  apply W868.OddSupport.cover_of_odd_difference graph id
  intro x y xy
  change Odd (x-y).support.card
  rcases xy with h | h
  · rw [positive_support_card h]
    decide
  · have same : (x-y).support = (y-x).support := by
      ext i
      simp [Finsupp.mem_support_iff,Finsupp.sub_apply,sub_eq_zero,ne_comm]
    rw [same,positive_support_card h]
    decide

/-- The edge-colouring theorem for the very same undirected graph. -/
theorem graph_finite_ramsey {K : Type} [Finite K] (paint : Sym2 Vertex → K) :
    ∃ x y z, graph.Adj x y ∧ graph.Adj y z ∧ graph.Adj x z ∧
      paint s(x,y) = paint s(y,z) ∧ paint s(y,z) = paint s(x,z) := by
  obtain ⟨x,y,z,_,_,_,xy,yz,xz,h,k⟩ := finite_cayley_ramsey (fun u v => paint s(u,v))
  exact ⟨x,y,z,Or.inl xy,Or.inl yz,Or.inl xz,h,k⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.positive_support_card
#print axioms W868.FiveWordRamsey.graph_countably_coverable
#print axioms W868.FiveWordRamsey.graph_finite_ramsey



namespace W868.FiveWord

inductive Trit where
  | zero | plus | minus
deriving DecidableEq, BEq

def Trit.neg : Trit → Trit
  | .zero => .zero
  | .plus => .minus
  | .minus => .plus

/-- Subtraction in F₃ on the representatives 0,1,-1. -/
def Trit.sub : Trit → Trit → Trit
  | .zero, b => b.neg
  | a, .zero => a
  | .plus, .plus | .minus, .minus => .zero
  | .plus, .minus => .minus
  | .minus, .plus => .plus

structure Column where
  a : Trit
  b : Trit
  c : Trit
deriving DecidableEq, BEq

structure Six (T : Type) where
  a : T
  b : T
  c : T
  ab : T
  ac : T
  bc : T
deriving DecidableEq, BEq

abbrev State := Six (List Trit)

def nilRows : State := ⟨[],[],[],[],[],[]⟩

def prepend : Trit → List Trit → List Trit
  | .zero, s => s
  | x, s => x :: s

def pop : Trit → List Trit → Option (List Trit)
  | .zero, s => some s
  | _, [] => none
  | x, y::s => if x == y then some s else none

def push (q : Column) (s : State) : State :=
  ⟨prepend q.a s.a, prepend q.b s.b, prepend q.c s.c,
    prepend (q.a.sub q.b) s.ab, prepend (q.a.sub q.c) s.ac, prepend (q.b.sub q.c) s.bc⟩

/-- The six signed nonzero-coordinate words of x,y,z,x-y,x-z,y-z, in order. -/
def words : List Column → State
  | [] => nilRows
  | q::qs => push q (words qs)

def advance (q : Column) (s : State) : Option State := do
  let a ← pop q.a s.a
  let b ← pop q.b s.b
  let c ← pop q.c s.c
  let ab ← pop (q.a.sub q.b) s.ab
  let ac ← pop (q.a.sub q.c) s.ac
  let bc ← pop (q.b.sub q.c) s.bc
  return ⟨a,b,c,ab,ac,bc⟩

private theorem pop_prepend (x : Trit) (s : List Trit) :
    pop x (prepend x s) = some s := by cases x <;> rfl

private theorem advance_push (q : Column) (s : State) : advance q (push q s) = some s := by
  cases s
  simp only [advance,push,pop_prepend]
  rfl

def zeroCol : Column := ⟨.zero,.zero,.zero⟩

def columns : List Column :=
  [⟨.zero,.zero,.zero⟩,⟨.zero,.zero,.plus⟩,⟨.zero,.zero,.minus⟩,⟨.zero,.plus,.zero⟩,⟨.zero,.plus,.plus⟩,⟨.zero,.plus,.minus⟩,⟨.zero,.minus,.zero⟩,⟨.zero,.minus,.plus⟩,⟨.zero,.minus,.minus⟩,⟨.plus,.zero,.zero⟩,⟨.plus,.zero,.plus⟩,⟨.plus,.zero,.minus⟩,⟨.plus,.plus,.zero⟩,⟨.plus,.plus,.plus⟩,⟨.plus,.plus,.minus⟩,⟨.plus,.minus,.zero⟩,⟨.plus,.minus,.plus⟩,⟨.plus,.minus,.minus⟩,⟨.minus,.zero,.zero⟩,⟨.minus,.zero,.plus⟩,⟨.minus,.zero,.minus⟩,⟨.minus,.plus,.zero⟩,⟨.minus,.plus,.plus⟩,⟨.minus,.plus,.minus⟩,⟨.minus,.minus,.zero⟩,⟨.minus,.minus,.plus⟩,⟨.minus,.minus,.minus⟩]

private theorem mem_columns (q : Column) : q ∈ columns := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;> simp [columns]

/-- A positive blocked result certifies exhaustion independent of the number
of remaining columns. Running out of depth without proving this returns false. -/
def blocked : Nat → State → Bool
  | 0, _ => false
  | fuel+1, s => (s != nilRows) && columns.all fun q =>
      if q = zeroCol then true else
        match advance q s with
        | none => true
        | some t => blocked fuel t

private inductive Realizes : State → Prop
  | done : Realizes nilRows
  | step {s t} (q : Column) (nz : q ≠ zeroCol) (ok : advance q s = some t)
      (tail : Realizes t) : Realizes s

private theorem words_realize (qs : List Column) : Realizes (words qs) := by
  induction qs with
  | nil => exact .done
  | cons q qs ih =>
    by_cases hz : q = zeroCol
    · subst q
      simpa [words, push, zeroCol, Trit.sub, Trit.neg, prepend] using ih
    · exact .step q hz (advance_push q (words qs)) ih

private theorem sound {fuel : Nat} {s : State} (pass : blocked fuel s = true) :
    ¬ Realizes s := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    intro real
    have pieces := (Bool.and_eq_true_iff).mp pass
    cases real with
    | done => exact Bool.noConfusion pieces.1
    | step q nz ok tail =>
      have h := List.all_eq_true.mp pieces.2 q (mem_columns q)
      apply ih _ tail
      simpa [nz,ok] using h

def pattern : Bool → List Trit
  | true => [.plus,.plus,.minus,.plus,.plus]
  | false => [.minus,.minus,.plus,.minus,.minus]

def signed (a b c ab ac bc : Bool) : State :=
  ⟨pattern a, pattern b, pattern c, pattern ab, pattern ac, pattern bc⟩

/-- Exhausting the finite frontier rules out every list of coordinate triples. -/
theorem no_of_blocked {fuel : Nat} {s : State} (pass : blocked fuel s = true) (qs : List Column) :
    words qs ≠ s := by
  intro eq
  exact sound pass (eq ▸ words_realize qs)

end W868.FiveWord

#print axioms W868.FiveWord.no_of_blocked



namespace W868.FiveWord

/-- Relabel the four vertices of a candidate tetrahedron, or negate all coordinates. -/
inductive Move where
  | swapAB | swapBC | swapOriginA | negate
deriving DecidableEq

def Move.column (m : Move) (p : Column) : Column :=
  match m with
  | .swapAB => ⟨p.b,p.a,p.c⟩
  | .swapBC => ⟨p.a,p.c,p.b⟩
  | .swapOriginA => ⟨p.a.neg,p.b.sub p.a,p.c.sub p.a⟩
  | .negate => ⟨p.a.neg,p.b.neg,p.c.neg⟩

def Move.relabel {U : Type} (m : Move) (neg : U → U) (p : Six U) : Six U :=
  match m with
  | .swapAB => ⟨p.b,p.a,p.c,neg p.ab,p.bc,p.ac⟩
  | .swapBC => ⟨p.a,p.c,p.b,p.ac,p.ab,neg p.bc⟩
  | .swapOriginA => ⟨neg p.a,neg p.ab,neg p.ac,neg p.b,neg p.c,p.bc⟩
  | .negate => ⟨neg p.a,neg p.b,neg p.c,neg p.ab,neg p.ac,neg p.bc⟩

private theorem push_relabel (m : Move) (p : Column) (s : State) :
    push (m.column p) (m.relabel (List.map Trit.neg) s) =
      m.relabel (List.map Trit.neg) (push p s) := by
  obtain ⟨a,b,c⟩ := p
  cases m <;> cases a <;> cases b <;> cases c <;> rfl

theorem words_relabel (m : Move) (qs : List Column) :
    words (qs.map m.column) = m.relabel (List.map Trit.neg) (words qs) := by
  induction qs with
  | nil => cases m <;> rfl
  | cons q qs ih => exact (congrArg (push (m.column q)) ih).trans (push_relabel m q (words qs))

def target (s : Six Bool) : State := signed s.a s.b s.c s.ab s.ac s.bc

def Excluded (s : Six Bool) : Prop := ∀ qs, words qs ≠ target s

private theorem neg_pattern (b : Bool) : (pattern b).map Trit.neg = pattern (!b) := by
  cases b <;> rfl

private theorem target_relabel (m : Move) (s : Six Bool) :
    m.relabel (List.map Trit.neg) (target s) = target (m.relabel Bool.not s) := by
  cases m <;> simp [Move.relabel,target,signed,neg_pattern]

theorem excluded_of_move (m : Move) (s : Six Bool) (h : Excluded (m.relabel Bool.not s)) :
    Excluded s := by
  intro qs eq
  apply h (qs.map m.column)
  rw [words_relabel, eq,target_relabel]

end W868.FiveWord

#print axioms W868.FiveWord.excluded_of_move



namespace W868.FiveWord

/-- A finite successor list is an overapproximation of all legal nonzero
coordinate continuations. It certifies a nonempty residual target. -/
def frontierPass (s : State) (next : List State) : Bool :=
  decide (s ≠ nilRows) && columns.all fun q =>
    if q = zeroCol then true else
      match advance q s with
      | none => true
      | some t => next.any (fun u => decide (t = u))

def Unreachable (s : State) : Prop := ∀ qs : List Column, words qs ≠ s

private theorem member_columns (q : Column) : q ∈ columns := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;> simp [columns]

private theorem pop_prepend' (x : Trit) (s : List Trit) :
    pop x (prepend x s) = some s := by cases x <;> rfl

private theorem advance_push' (q : Column) (s : State) : advance q (push q s) = some s := by
  cases s
  simp only [advance,push,pop_prepend']
  rfl

theorem unreachable_of_frontier {s : State} (next : List State)
    (pass : frontierPass s next = true) (tail : ∀ t ∈ next, Unreachable t) :
    Unreachable s := by
  have pieces := Bool.and_eq_true_iff.mp pass
  intro qs
  induction qs with
  | nil =>
    intro hit
    exact (of_decide_eq_true pieces.1) hit.symm
  | cons q qs ih =>
    intro hit
    by_cases hz : q = zeroCol
    · subst q
      apply ih
      simpa [words,push,zeroCol,Trit.sub,Trit.neg,prepend] using hit
    · have step : advance q s = some (words qs) := by
        rw [← hit]
        exact advance_push' q (words qs)
      have valid := List.all_eq_true.mp pieces.2 q (member_columns q)
      have found : next.any (fun u => decide (words qs = u)) = true := by
        simpa [hz,step] using valid
      obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp found
      exact tail t ht qs (of_decide_eq_true eq)

theorem empty_unreachable (t : State) (h : t ∈ ([] : List State)) : Unreachable t :=
  (List.not_mem_nil h).elim

theorem cons_unreachable {head : State} {rest : List State}
    (h : Unreachable head) (r : ∀ t ∈ rest, Unreachable t) :
    ∀ t ∈ head :: rest, Unreachable t := by
  intro t ht
  rcases List.mem_cons.mp ht with eq | mem
  · exact eq ▸ h
  · exact r t mem

end W868.FiveWord

#print axioms W868.FiveWord.unreachable_of_frontier

namespace W868.FiveWord
namespace Certificate
def row0 : List Trit := []
def row1 : List Trit := [.plus]
def row2 : List Trit := [.plus,.plus]
def row3 : List Trit := [.plus,.plus,.minus,.plus,.plus]
def row4 : List Trit := [.plus,.minus,.plus,.plus]
def row5 : List Trit := [.plus,.minus,.minus]
def row6 : List Trit := [.minus]
def row7 : List Trit := [.minus,.plus,.plus]
def row8 : List Trit := [.minus,.plus,.minus,.minus]
def row9 : List Trit := [.minus,.minus]
def row10 : List Trit := [.minus,.minus,.plus,.minus,.minus]
def state0 : State := ⟨row0,row0,row9,row0,row6,row6⟩
theorem reject0 : Unreachable state0 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state1 : State := ⟨row0,row6,row0,row9,row0,row6⟩
theorem reject1 : Unreachable state1 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state2 : State := ⟨row0,row0,row0,row0,row0,row10⟩
theorem reject2 : Unreachable state2 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state3 : State := ⟨row0,row0,row0,row10,row0,row0⟩
theorem reject3 : Unreachable state3 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state4 : State := ⟨row0,row0,row10,row0,row0,row0⟩
theorem reject4 : Unreachable state4 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state5 : State := ⟨row0,row10,row0,row0,row0,row0⟩
theorem reject5 : Unreachable state5 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state6 : State := ⟨row0,row0,row8,row0,row6,row6⟩
theorem reject6 : Unreachable state6 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state7 : State := ⟨row0,row6,row0,row8,row0,row6⟩
theorem reject7 : Unreachable state7 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state8 : State := ⟨row0,row0,row5,row0,row9,row9⟩
theorem reject8 : Unreachable state8 :=
  unreachable_of_frontier [state0] (by rfl) (cons_unreachable reject0 empty_unreachable)
def state9 : State := ⟨row0,row9,row0,row5,row0,row9⟩
theorem reject9 : Unreachable state9 :=
  unreachable_of_frontier [state1] (by rfl) (cons_unreachable reject1 empty_unreachable)
def state10 : State := ⟨row6,row0,row0,row6,row6,row10⟩
theorem reject10 : Unreachable state10 :=
  unreachable_of_frontier [state2] (by rfl) (cons_unreachable reject2 empty_unreachable)
def state11 : State := ⟨row6,row0,row10,row6,row6,row0⟩
theorem reject11 : Unreachable state11 :=
  unreachable_of_frontier [state4] (by rfl) (cons_unreachable reject4 empty_unreachable)
def state12 : State := ⟨row6,row6,row6,row0,row0,row10⟩
theorem reject12 : Unreachable state12 :=
  unreachable_of_frontier [state2] (by rfl) (cons_unreachable reject2 empty_unreachable)
def state13 : State := ⟨row6,row6,row6,row10,row0,row0⟩
theorem reject13 : Unreachable state13 :=
  unreachable_of_frontier [state3] (by rfl) (cons_unreachable reject3 empty_unreachable)
def state14 : State := ⟨row0,row0,row9,row10,row6,row6⟩
theorem reject14 : Unreachable state14 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state15 : State := ⟨row0,row6,row10,row9,row0,row6⟩
theorem reject15 : Unreachable state15 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state16 : State := ⟨row6,row6,row0,row10,row6,row6⟩
theorem reject16 : Unreachable state16 :=
  unreachable_of_frontier [state3,state7] (by rfl) (cons_unreachable reject3 (cons_unreachable reject7 empty_unreachable))
def state17 : State := ⟨row6,row6,row10,row0,row6,row6⟩
theorem reject17 : Unreachable state17 :=
  unreachable_of_frontier [state6,state4] (by rfl) (cons_unreachable reject6 (cons_unreachable reject4 empty_unreachable))
def state18 : State := ⟨row0,row0,row6,row10,row9,row9⟩
theorem reject18 : Unreachable state18 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state19 : State := ⟨row0,row0,row10,row10,row0,row0⟩
theorem reject19 : Unreachable state19 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state20 : State := ⟨row0,row6,row8,row9,row6,row9⟩
theorem reject20 : Unreachable state20 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state21 : State := ⟨row0,row6,row9,row8,row6,row9⟩
theorem reject21 : Unreachable state21 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state22 : State := ⟨row0,row6,row9,row9,row6,row8⟩
theorem reject22 : Unreachable state22 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state23 : State := ⟨row0,row9,row10,row6,row0,row9⟩
theorem reject23 : Unreachable state23 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state24 : State := ⟨row6,row0,row10,row5,row6,row0⟩
theorem reject24 : Unreachable state24 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state25 : State := ⟨row6,row6,row5,row10,row0,row0⟩
theorem reject25 : Unreachable state25 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state26 : State := ⟨row6,row6,row8,row0,row9,row9⟩
theorem reject26 : Unreachable state26 :=
  unreachable_of_frontier [state8,state6] (by rfl) (cons_unreachable reject8 (cons_unreachable reject6 empty_unreachable))
def state27 : State := ⟨row6,row9,row0,row8,row6,row9⟩
theorem reject27 : Unreachable state27 :=
  unreachable_of_frontier [state7,state9] (by rfl) (cons_unreachable reject7 (cons_unreachable reject9 empty_unreachable))
def state28 : State := ⟨row6,row10,row1,row6,row1,row6⟩
theorem reject28 : Unreachable state28 :=
  unreachable_of_frontier [state5] (by rfl) (cons_unreachable reject5 empty_unreachable)
def state29 : State := ⟨row0,row0,row8,row10,row6,row6⟩
theorem reject29 : Unreachable state29 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state30 : State := ⟨row0,row6,row6,row9,row9,row10⟩
theorem reject30 : Unreachable state30 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state31 : State := ⟨row0,row6,row10,row8,row0,row6⟩
theorem reject31 : Unreachable state31 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state32 : State := ⟨row0,row9,row9,row6,row6,row10⟩
theorem reject32 : Unreachable state32 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state33 : State := ⟨row6,row0,row8,row5,row9,row6⟩
theorem reject33 : Unreachable state33 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state34 : State := ⟨row6,row9,row5,row8,row0,row6⟩
theorem reject34 : Unreachable state34 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state35 : State := ⟨row9,row0,row0,row9,row9,row10⟩
theorem reject35 : Unreachable state35 :=
  unreachable_of_frontier [state10] (by rfl) (cons_unreachable reject10 empty_unreachable)
def state36 : State := ⟨row9,row0,row10,row9,row9,row0⟩
theorem reject36 : Unreachable state36 :=
  unreachable_of_frontier [state11] (by rfl) (cons_unreachable reject11 empty_unreachable)
def state37 : State := ⟨row9,row9,row9,row0,row0,row10⟩
theorem reject37 : Unreachable state37 :=
  unreachable_of_frontier [state12] (by rfl) (cons_unreachable reject12 empty_unreachable)
def state38 : State := ⟨row9,row9,row9,row10,row0,row0⟩
theorem reject38 : Unreachable state38 :=
  unreachable_of_frontier [state13] (by rfl) (cons_unreachable reject13 empty_unreachable)
def state39 : State := ⟨row0,row0,row5,row10,row9,row9⟩
theorem reject39 : Unreachable state39 :=
  unreachable_of_frontier [state14] (by rfl) (cons_unreachable reject14 empty_unreachable)
def state40 : State := ⟨row0,row5,row9,row9,row6,row8⟩
theorem reject40 : Unreachable state40 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state41 : State := ⟨row0,row6,row8,row8,row6,row9⟩
theorem reject41 : Unreachable state41 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state42 : State := ⟨row0,row6,row9,row9,row5,row8⟩
theorem reject42 : Unreachable state42 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state43 : State := ⟨row0,row9,row10,row5,row0,row9⟩
theorem reject43 : Unreachable state43 :=
  unreachable_of_frontier [state15] (by rfl) (cons_unreachable reject15 empty_unreachable)
def state44 : State := ⟨row6,row0,row0,row5,row5,row10⟩
theorem reject44 : Unreachable state44 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state45 : State := ⟨row6,row5,row5,row0,row0,row10⟩
theorem reject45 : Unreachable state45 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state46 : State := ⟨row6,row5,row8,row0,row9,row9⟩
theorem reject46 : Unreachable state46 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state47 : State := ⟨row6,row9,row0,row8,row5,row9⟩
theorem reject47 : Unreachable state47 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state48 : State := ⟨row9,row0,row6,row9,row5,row8⟩
theorem reject48 : Unreachable state48 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state49 : State := ⟨row9,row5,row9,row6,row0,row8⟩
theorem reject49 : Unreachable state49 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state50 : State := ⟨row0,row0,row9,row10,row5,row5⟩
theorem reject50 : Unreachable state50 :=
  unreachable_of_frontier [state18] (by rfl) (cons_unreachable reject18 empty_unreachable)
def state51 : State := ⟨row0,row5,row10,row9,row0,row5⟩
theorem reject51 : Unreachable state51 :=
  unreachable_of_frontier [state23] (by rfl) (cons_unreachable reject23 empty_unreachable)
def state52 : State := ⟨row6,row5,row10,row0,row6,row5⟩
theorem reject52 : Unreachable state52 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state53 : State := ⟨row6,row6,row0,row10,row5,row5⟩
theorem reject53 : Unreachable state53 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state54 : State := ⟨row6,row6,row9,row10,row9,row9⟩
theorem reject54 : Unreachable state54 :=
  unreachable_of_frontier [state18,state14,state21] (by rfl) (cons_unreachable reject18 (cons_unreachable reject14 (cons_unreachable reject21 empty_unreachable)))
def state55 : State := ⟨row6,row9,row10,row9,row6,row9⟩
theorem reject55 : Unreachable state55 :=
  unreachable_of_frontier [state20,state15,state23] (by rfl) (cons_unreachable reject20 (cons_unreachable reject15 (cons_unreachable reject23 empty_unreachable)))
def state56 : State := ⟨row9,row9,row0,row10,row9,row9⟩
theorem reject56 : Unreachable state56 :=
  unreachable_of_frontier [state16,state27] (by rfl) (cons_unreachable reject16 (cons_unreachable reject27 empty_unreachable))
def state57 : State := ⟨row9,row9,row10,row0,row9,row9⟩
theorem reject57 : Unreachable state57 :=
  unreachable_of_frontier [state26,state17] (by rfl) (cons_unreachable reject26 (cons_unreachable reject17 empty_unreachable))
def state58 : State := ⟨row0,row0,row6,row10,row8,row8⟩
theorem reject58 : Unreachable state58 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state59 : State := ⟨row0,row5,row8,row9,row6,row8⟩
theorem reject59 : Unreachable state59 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state60 : State := ⟨row0,row6,row9,row8,row5,row8⟩
theorem reject60 : Unreachable state60 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state61 : State := ⟨row0,row8,row10,row6,row0,row8⟩
theorem reject61 : Unreachable state61 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state62 : State := ⟨row6,row6,row10,row10,row6,row6⟩
theorem reject62 : Unreachable state62 :=
  unreachable_of_frontier [state29,state19,state31] (by rfl) (cons_unreachable reject29 (cons_unreachable reject19 (cons_unreachable reject31 empty_unreachable)))
def state63 : State := ⟨row6,row9,row9,row9,row9,row10⟩
theorem reject63 : Unreachable state63 :=
  unreachable_of_frontier [state30,state22,state32] (by rfl) (cons_unreachable reject30 (cons_unreachable reject22 (cons_unreachable reject32 empty_unreachable)))
def state64 : State := ⟨row9,row6,row10,row5,row9,row6⟩
theorem reject64 : Unreachable state64 :=
  unreachable_of_frontier [state33,state24,state36] (by rfl) (cons_unreachable reject33 (cons_unreachable reject24 (cons_unreachable reject36 empty_unreachable)))
def state65 : State := ⟨row9,row9,row5,row10,row6,row6⟩
theorem reject65 : Unreachable state65 :=
  unreachable_of_frontier [state25,state34,state38] (by rfl) (cons_unreachable reject25 (cons_unreachable reject34 (cons_unreachable reject38 empty_unreachable)))
def state66 : State := ⟨row0,row0,row0,row10,row3,row10⟩
theorem reject66 : Unreachable state66 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state67 : State := ⟨row0,row0,row0,row10,row10,row10⟩
theorem reject67 : Unreachable state67 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state68 : State := ⟨row0,row5,row5,row9,row9,row10⟩
theorem reject68 : Unreachable state68 :=
  unreachable_of_frontier [state40,state32] (by rfl) (cons_unreachable reject40 (cons_unreachable reject32 empty_unreachable))
def state69 : State := ⟨row0,row6,row6,row8,row8,row10⟩
theorem reject69 : Unreachable state69 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state70 : State := ⟨row0,row8,row8,row6,row6,row10⟩
theorem reject70 : Unreachable state70 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state71 : State := ⟨row0,row9,row9,row5,row5,row10⟩
theorem reject71 : Unreachable state71 :=
  unreachable_of_frontier [state30,state42] (by rfl) (cons_unreachable reject30 (cons_unreachable reject42 empty_unreachable))
def state72 : State := ⟨row0,row10,row10,row0,row0,row10⟩
theorem reject72 : Unreachable state72 :=
  unreachable_of_frontier [] (by rfl) empty_unreachable
def state73 : State := ⟨row6,row6,row8,row10,row9,row9⟩
theorem reject73 : Unreachable state73 :=
  unreachable_of_frontier [state39,state29,state41] (by rfl) (cons_unreachable reject39 (cons_unreachable reject29 (cons_unreachable reject41 empty_unreachable)))
def state74 : State := ⟨row6,row9,row10,row8,row6,row9⟩
theorem reject74 : Unreachable state74 :=
  unreachable_of_frontier [state41,state31,state43] (by rfl) (cons_unreachable reject41 (cons_unreachable reject31 (cons_unreachable reject43 empty_unreachable)))
def state75 : State := ⟨row9,row5,row5,row6,row6,row10⟩
theorem reject75 : Unreachable state75 :=
  unreachable_of_frontier [state45,state49,state37] (by rfl) (cons_unreachable reject45 (cons_unreachable reject49 (cons_unreachable reject37 empty_unreachable)))
def state76 : State := ⟨row9,row6,row6,row5,row5,row10⟩
theorem reject76 : Unreachable state76 :=
  unreachable_of_frontier [state44,state35,state48] (by rfl) (cons_unreachable reject44 (cons_unreachable reject35 (cons_unreachable reject48 empty_unreachable)))
def state77 : State := ⟨row9,row10,row2,row9,row2,row9⟩
theorem reject77 : Unreachable state77 :=
  unreachable_of_frontier [state28] (by rfl) (cons_unreachable reject28 empty_unreachable)
def state78 : State := ⟨row9,row5,row10,row6,row9,row5⟩
theorem reject78 : Unreachable state78 :=
  unreachable_of_frontier [state46,state52,state57] (by rfl) (cons_unreachable reject46 (cons_unreachable reject52 (cons_unreachable reject57 empty_unreachable)))
def state79 : State := ⟨row9,row9,row6,row10,row5,row5⟩
theorem reject79 : Unreachable state79 :=
  unreachable_of_frontier [state53,state47,state56] (by rfl) (cons_unreachable reject53 (cons_unreachable reject47 (cons_unreachable reject56 empty_unreachable)))
def state80 : State := ⟨row6,row6,row9,row10,row8,row8⟩
theorem reject80 : Unreachable state80 :=
  unreachable_of_frontier [state58,state50,state60] (by rfl) (cons_unreachable reject58 (cons_unreachable reject50 (cons_unreachable reject60 empty_unreachable)))
def state81 : State := ⟨row6,row8,row10,row9,row6,row8⟩
theorem reject81 : Unreachable state81 :=
  unreachable_of_frontier [state59,state51,state61] (by rfl) (cons_unreachable reject59 (cons_unreachable reject51 (cons_unreachable reject61 empty_unreachable)))
def state82 : State := ⟨row6,row6,row6,row10,row3,row10⟩
theorem reject82 : Unreachable state82 :=
  unreachable_of_frontier [state66] (by rfl) (cons_unreachable reject66 empty_unreachable)
def state83 : State := ⟨row6,row6,row6,row10,row10,row10⟩
theorem reject83 : Unreachable state83 :=
  unreachable_of_frontier [state67,state58,state69] (by rfl) (cons_unreachable reject67 (cons_unreachable reject58 (cons_unreachable reject69 empty_unreachable)))
def state84 : State := ⟨row6,row8,row8,row9,row9,row10⟩
theorem reject84 : Unreachable state84 :=
  unreachable_of_frontier [state68,state59,state70] (by rfl) (cons_unreachable reject68 (cons_unreachable reject59 (cons_unreachable reject70 empty_unreachable)))
def state85 : State := ⟨row6,row9,row9,row8,row8,row10⟩
theorem reject85 : Unreachable state85 :=
  unreachable_of_frontier [state69,state60,state71] (by rfl) (cons_unreachable reject69 (cons_unreachable reject60 (cons_unreachable reject71 empty_unreachable)))
def state86 : State := ⟨row6,row10,row10,row6,row6,row10⟩
theorem reject86 : Unreachable state86 :=
  unreachable_of_frontier [state70,state61,state72] (by rfl) (cons_unreachable reject70 (cons_unreachable reject61 (cons_unreachable reject72 empty_unreachable)))
def state87 : State := ⟨row9,row5,row10,row5,row9,row5⟩
theorem reject87 : Unreachable state87 :=
  unreachable_of_frontier [state55] (by rfl) (cons_unreachable reject55 empty_unreachable)
def state88 : State := ⟨row9,row9,row5,row10,row5,row5⟩
theorem reject88 : Unreachable state88 :=
  unreachable_of_frontier [state54] (by rfl) (cons_unreachable reject54 empty_unreachable)
def state89 : State := ⟨row9,row9,row10,row10,row9,row9⟩
theorem reject89 : Unreachable state89 :=
  unreachable_of_frontier [state73,state62,state74] (by rfl) (cons_unreachable reject73 (cons_unreachable reject62 (cons_unreachable reject74 empty_unreachable)))
def state90 : State := ⟨row5,row5,row8,row10,row9,row9⟩
theorem reject90 : Unreachable state90 :=
  unreachable_of_frontier [state65] (by rfl) (cons_unreachable reject65 empty_unreachable)
def state91 : State := ⟨row5,row9,row10,row8,row5,row9⟩
theorem reject91 : Unreachable state91 :=
  unreachable_of_frontier [state64] (by rfl) (cons_unreachable reject64 empty_unreachable)
def state92 : State := ⟨row9,row5,row5,row5,row5,row10⟩
theorem reject92 : Unreachable state92 :=
  unreachable_of_frontier [state63] (by rfl) (cons_unreachable reject63 empty_unreachable)
def state93 : State := ⟨row5,row8,row8,row9,row9,row10⟩
theorem reject93 : Unreachable state93 :=
  unreachable_of_frontier [state75] (by rfl) (cons_unreachable reject75 empty_unreachable)
def state94 : State := ⟨row5,row9,row9,row8,row8,row10⟩
theorem reject94 : Unreachable state94 :=
  unreachable_of_frontier [state76] (by rfl) (cons_unreachable reject76 empty_unreachable)
def state95 : State := ⟨row5,row10,row7,row5,row7,row5⟩
theorem reject95 : Unreachable state95 :=
  unreachable_of_frontier [state77] (by rfl) (cons_unreachable reject77 empty_unreachable)
def state96 : State := ⟨row5,row5,row9,row10,row8,row8⟩
theorem reject96 : Unreachable state96 :=
  unreachable_of_frontier [state79] (by rfl) (cons_unreachable reject79 empty_unreachable)
def state97 : State := ⟨row5,row8,row10,row9,row5,row8⟩
theorem reject97 : Unreachable state97 :=
  unreachable_of_frontier [state78] (by rfl) (cons_unreachable reject78 empty_unreachable)
def state98 : State := ⟨row9,row9,row9,row10,row3,row10⟩
theorem reject98 : Unreachable state98 :=
  unreachable_of_frontier [state82] (by rfl) (cons_unreachable reject82 empty_unreachable)
def state99 : State := ⟨row9,row9,row9,row10,row10,row10⟩
theorem reject99 : Unreachable state99 :=
  unreachable_of_frontier [state83,state80,state85] (by rfl) (cons_unreachable reject83 (cons_unreachable reject80 (cons_unreachable reject85 empty_unreachable)))
def state100 : State := ⟨row9,row10,row10,row9,row9,row10⟩
theorem reject100 : Unreachable state100 :=
  unreachable_of_frontier [state84,state81,state86] (by rfl) (cons_unreachable reject84 (cons_unreachable reject81 (cons_unreachable reject86 empty_unreachable)))
def state101 : State := ⟨row5,row5,row10,row10,row5,row5⟩
theorem reject101 : Unreachable state101 :=
  unreachable_of_frontier [state90,state91,state89] (by rfl) (cons_unreachable reject90 (cons_unreachable reject91 (cons_unreachable reject89 empty_unreachable)))
def state102 : State := ⟨row5,row5,row8,row10,row8,row8⟩
theorem reject102 : Unreachable state102 :=
  unreachable_of_frontier [state88] (by rfl) (cons_unreachable reject88 empty_unreachable)
def state103 : State := ⟨row5,row8,row10,row8,row5,row8⟩
theorem reject103 : Unreachable state103 :=
  unreachable_of_frontier [state87] (by rfl) (cons_unreachable reject87 empty_unreachable)
def state104 : State := ⟨row5,row5,row5,row10,row3,row10⟩
theorem reject104 : Unreachable state104 :=
  unreachable_of_frontier [state98] (by rfl) (cons_unreachable reject98 empty_unreachable)
def state105 : State := ⟨row5,row5,row5,row10,row10,row10⟩
theorem reject105 : Unreachable state105 :=
  unreachable_of_frontier [state96,state94,state99] (by rfl) (cons_unreachable reject96 (cons_unreachable reject94 (cons_unreachable reject99 empty_unreachable)))
def state106 : State := ⟨row5,row8,row8,row8,row8,row10⟩
theorem reject106 : Unreachable state106 :=
  unreachable_of_frontier [state92] (by rfl) (cons_unreachable reject92 empty_unreachable)
def state107 : State := ⟨row5,row10,row10,row5,row5,row10⟩
theorem reject107 : Unreachable state107 :=
  unreachable_of_frontier [state93,state97,state100] (by rfl) (cons_unreachable reject93 (cons_unreachable reject97 (cons_unreachable reject100 empty_unreachable)))
def state108 : State := ⟨row8,row10,row4,row8,row4,row8⟩
theorem reject108 : Unreachable state108 :=
  unreachable_of_frontier [state95] (by rfl) (cons_unreachable reject95 empty_unreachable)
def state109 : State := ⟨row8,row8,row10,row10,row8,row8⟩
theorem reject109 : Unreachable state109 :=
  unreachable_of_frontier [state102,state101,state103] (by rfl) (cons_unreachable reject102 (cons_unreachable reject101 (cons_unreachable reject103 empty_unreachable)))
def state110 : State := ⟨row8,row8,row8,row10,row3,row10⟩
theorem reject110 : Unreachable state110 :=
  unreachable_of_frontier [state104] (by rfl) (cons_unreachable reject104 empty_unreachable)
def state111 : State := ⟨row8,row8,row8,row10,row10,row10⟩
theorem reject111 : Unreachable state111 :=
  unreachable_of_frontier [state105,state102,state106] (by rfl) (cons_unreachable reject105 (cons_unreachable reject102 (cons_unreachable reject106 empty_unreachable)))
def state112 : State := ⟨row8,row10,row10,row8,row8,row10⟩
theorem reject112 : Unreachable state112 :=
  unreachable_of_frontier [state106,state103,state107] (by rfl) (cons_unreachable reject106 (cons_unreachable reject103 (cons_unreachable reject107 empty_unreachable)))
def state113 : State := ⟨row10,row10,row3,row10,row3,row10⟩
theorem reject113 : Unreachable state113 :=
  unreachable_of_frontier [state108] (by rfl) (cons_unreachable reject108 empty_unreachable)
def state114 : State := ⟨row10,row10,row10,row10,row3,row10⟩
theorem reject114 : Unreachable state114 :=
  unreachable_of_frontier [state110] (by rfl) (cons_unreachable reject110 empty_unreachable)
def state115 : State := ⟨row10,row10,row10,row10,row10,row10⟩
theorem reject115 : Unreachable state115 :=
  unreachable_of_frontier [state111,state109,state112] (by rfl) (cons_unreachable reject111 (cons_unreachable reject109 (cons_unreachable reject112 empty_unreachable)))
end Certificate
open Certificate

private theorem seed000000 : Excluded ⟨false,false,false,false,false,false⟩ := reject115
private theorem seed000010 : Excluded ⟨false,false,false,false,true,false⟩ := reject114
private theorem seed001010 : Excluded ⟨false,false,true,false,true,false⟩ := reject113
theorem all_signs (a b c ab ac bc : Bool) : Excluded ⟨a,b,c,ab,ac,bc⟩ :=
  match a,b,c,ab,ac,bc with
  | false,false,false,false,false,false => seed000000
  | false,false,false,false,false,true => (excluded_of_move .swapBC _ seed000000)
  | false,false,false,false,true,false => seed000010
  | false,false,false,false,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ seed000000))
  | false,false,false,true,false,false => (excluded_of_move .swapAB _ seed000000)
  | false,false,false,true,false,true => (excluded_of_move .swapAB _ seed000010)
  | false,false,false,true,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed000000))
  | false,false,false,true,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ seed000000)))
  | false,false,true,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000))))
  | false,false,true,false,false,true => (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010))
  | false,false,true,false,true,false => seed001010
  | false,false,true,false,true,true => (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed001010))
  | false,false,true,true,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000)))))
  | false,false,true,true,false,true => (excluded_of_move .swapAB _ seed001010)
  | false,false,true,true,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010)))
  | false,false,true,true,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed001010)))
  | false,true,false,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010)))
  | false,true,false,false,false,true => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000)))
  | false,true,false,false,true,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ seed001010))
  | false,true,false,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed000000)))))
  | false,true,false,true,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed001010)))
  | false,true,false,true,false,true => (excluded_of_move .swapBC _ seed001010)
  | false,true,false,true,true,false => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed001010)))
  | false,true,false,true,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010))))
  | false,true,true,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000))))
  | false,true,true,false,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000)))
  | false,true,true,false,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed001010)))
  | false,true,true,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ seed000010)))
  | false,true,true,true,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000010))))
  | false,true,true,true,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .negate _ seed001010)))
  | false,true,true,true,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed001010))))
  | false,true,true,true,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ seed001010)))
  | true,false,false,false,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed001010))))
  | true,false,false,false,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed001010))))
  | true,false,false,false,true,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed001010))
  | true,false,false,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010)))))
  | true,false,false,true,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .negate _ seed000010))))
  | true,false,false,true,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ seed001010)))
  | true,false,false,true,true,false => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed000000)))
  | true,false,false,true,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ seed000000))))
  | true,false,true,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000010)))
  | true,false,true,false,false,true => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed001010)))
  | true,false,true,false,true,false => (excluded_of_move .swapBC _ (excluded_of_move .negate _ seed001010))
  | true,false,true,false,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ seed001010))
  | true,false,true,true,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000)))))
  | true,false,true,true,false,true => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed001010))
  | true,false,true,true,true,false => (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000))
  | true,false,true,true,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ seed000010))
  | true,true,false,false,false,false => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed001010))
  | true,true,false,false,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000010))
  | true,true,false,false,true,false => (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed001010))
  | true,true,false,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000))))
  | true,true,false,true,false,false => (excluded_of_move .swapOriginA _ seed001010)
  | true,true,false,true,false,true => (excluded_of_move .negate _ seed001010)
  | true,true,false,true,true,false => (excluded_of_move .swapOriginA _ seed000010)
  | true,true,false,true,true,true => (excluded_of_move .swapBC _ (excluded_of_move .swapOriginA _ (excluded_of_move .swapAB _ seed000000)))
  | true,true,true,false,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000000)))
  | true,true,true,false,false,true => (excluded_of_move .swapAB _ (excluded_of_move .swapOriginA _ seed000000))
  | true,true,true,false,true,false => (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000010))
  | true,true,true,false,true,true => (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000))
  | true,true,true,true,false,false => (excluded_of_move .swapBC _ (excluded_of_move .swapAB _ (excluded_of_move .negate _ seed000000)))
  | true,true,true,true,false,true => (excluded_of_move .negate _ seed000010)
  | true,true,true,true,true,false => (excluded_of_move .swapOriginA _ seed000000)
  | true,true,true,true,true,true => (excluded_of_move .negate _ seed000000)

/-- The six directions of a tetrahedron cannot all have five-symbol word (++-++) up to sign. -/
theorem no_tetrahedron (qs : List Column) (a b c ab ac bc : Bool) :
    words qs ≠ signed a b c ab ac bc := all_signs a b c ab ac bc qs
end W868.FiveWord

#print axioms W868.FiveWord.no_tetrahedron


namespace W868.FiveWordCoordinates

universe u

open W868.FiveWord

def coeff (a : Fin 3) : Trit := if a=0 then .zero else if a=1 then .plus else .minus

def row {I : Type u} (x y : I → Fin 3) : List I → List Trit
  | [] => []
  | i::is => prepend (coeff (y i - x i)) (row x y is)

private theorem delta_opposite : ∀ (a b : Fin 3), coeff (a-b) = (coeff (b-a)).neg := by decide
private theorem delta_delta : ∀ (o a b : Fin 3),
    (coeff (a-o)).sub (coeff (b-o)) = coeff (a-b) := by decide
private theorem delta_same : ∀ a : Fin 3, coeff (a-a) = .zero := by decide
private theorem delta_separate : ∀ a b : Fin 3, a≠b → coeff (b-a) ≠ .zero := by decide

theorem prepend_from_difference (a b : Fin 3) (xs : List Trit) :
    prepend (coeff (b-a)) xs = if a=b then xs else coeff (b-a)::xs := by
  if eq : a=b then
    subst b
    rw [delta_same]
    simp [prepend]
  else
    have ne := delta_separate a b eq
    cases e : coeff (b-a) <;> simp_all [prepend]

private theorem prepend_neg (a : Trit) (xs : List Trit) :
    prepend a.neg (xs.map Trit.neg) = (prepend a xs).map Trit.neg := by
  cases a <;> rfl

theorem row_opposite {I : Type u} (x y : I → Fin 3) (is : List I) :
    row y x is = (row x y is).map Trit.neg := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change prepend (coeff (x i-y i)) _ = (prepend (coeff (y i-x i)) _).map Trit.neg
    rw [delta_opposite (x i) (y i),ih,prepend_neg]

private theorem prepend_append (a : Trit) (xs ys : List Trit) :
    prepend a (xs++ys) = prepend a xs ++ ys := by cases a <;> rfl

theorem row_append {I : Type u} (x y : I → Fin 3) (xs ys : List I) :
    row x y (xs++ys) = row x y xs ++ row x y ys := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append,row,ih,prepend_append]

theorem stabilizes (x y : Nat → Fin 3) (n : Nat) (tail : ∀ i : Nat, (n ≤ i) → (x i = y i))
    (N : Nat) (le : n≤N) : row x y (List.range N) = row x y (List.range n) := by
  have step : ∀ k : Nat, row x y (List.range (n+k)) = row x y (List.range n) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ, List.range_succ, row_append, ih]
      have inactive : coeff (y (n+k) - x (n+k)) = .zero := by
        rw [tail (n+k) (by omega),delta_same]
      simp only [row,inactive,prepend,List.append_nil]
  simpa [Nat.add_sub_of_le le] using step (N-n)

def SignedRow (x y : Nat → Fin 3) : Prop :=
  ∃ n : Nat, ∃ b : Bool, ∀ N : Nat, (n ≤ N) → row x y (List.range N) = pattern b

theorem signed_of_positive (x y : Nat → Fin 3) (n : Nat) (tail : ∀ i : Nat, (n ≤ i) → (x i = y i))
    (rep : row x y (List.range n) = pattern true) :
    SignedRow x y ∧ SignedRow y x := by
  refine ⟨⟨n,true,fun N le => (stabilizes x y n tail N le).trans rep⟩,n,false,?_⟩
  intro N le
  rw [row_opposite x y,stabilizes x y n tail N le,rep]
  rfl

def columnsFor {I : Type u} (o a b c : I → Fin 3) (is : List I) : List Column :=
  is.map fun i => ⟨coeff (a i-o i),coeff (b i-o i),coeff (c i-o i)⟩

theorem six_rows {I : Type u} (o a b c : I → Fin 3) (is : List I) :
    words (columnsFor o a b c is) =
    ⟨row o a is,row o b is,row o c is,row b a is,row c a is,row c b is⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [columnsFor,List.map_cons,words,row,push] at *
                    rw [ih]
                    simp only [delta_delta]

/-- A single finite coordinate prefix realizes all six signed differences
of a putative four-clique. The obstruction on arbitrary column lists is
supplied as a parameter so the finite certificate can be checked separately. -/
theorem no_four (noTet : ∀ (qs : List Column) (a b c ab ac bc : Bool),
    words qs ≠ signed a b c ab ac bc)
    {o a b c : Nat → Fin 3} (oa : SignedRow o a) (ob : SignedRow o b) (oc : SignedRow o c)
    (ba : SignedRow b a) (ca : SignedRow c a) (cb : SignedRow c b) : False := by
  obtain ⟨n₀,s₀,h₀⟩ := oa
  obtain ⟨n₁,s₁,h₁⟩ := ob
  obtain ⟨n₂,s₂,h₂⟩ := oc
  obtain ⟨n₃,s₃,h₃⟩ := ba
  obtain ⟨n₄,s₄,h₄⟩ := ca
  obtain ⟨n₅,s₅,h₅⟩ := cb
  let N := n₀+n₁+n₂+n₃+n₄+n₅
  apply noTet (columnsFor o a b c (List.range N)) s₀ s₁ s₂ s₃ s₄ s₅
  rw [six_rows,h₀ N (by dsimp [N];omega),h₁ N (by dsimp [N];omega),
    h₂ N (by dsimp [N];omega),h₃ N (by dsimp [N];omega),
    h₄ N (by dsimp [N];omega),h₅ N (by dsimp [N];omega)]
  rfl

end W868.FiveWordCoordinates

#print axioms W868.FiveWordCoordinates.signed_of_positive
#print axioms W868.FiveWordCoordinates.six_rows
#print axioms W868.FiveWordCoordinates.no_four


namespace W868.FiveWordRamsey

open W868.FiveWordCoordinates

/-- Sampling at the ordered natural numbers below n gives the defined initial segment. -/
private theorem initial_eq_range (x : Vertex) (n : ℕ) :
    initial n x = (List.range n).map (fun i => x i) := by
  apply List.ext_getElem
  · simp [initial]
  · intro i hi hj
    simp [initial]

private theorem row_matches_differences (x y : ℕ → Fin 3) (ids : List ℕ) :
    row x y ids = (differences (ids.map x) (ids.map y)).map coeff := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [row,List.map_cons,differences,prepend_from_difference]
    by_cases h : x i = y i
    · simp [h,ih]
    · simp [h,ih]

theorem signed_rows_of_positive {x y : Vertex} (h : PositiveVector x y) :
    SignedRow x y ∧ SignedRow y x := by
  obtain ⟨n,beyond,word⟩ := h
  apply signed_of_positive _ _ n beyond
  rw [row_matches_differences,← initial_eq_range x n,← initial_eq_range y n,word]
  rfl

/-- Applies the arbitrary finite column-list obstruction to the actual direct-sum
vertices and the six undirected signed-generator adjacencies. -/
theorem no_four_positiveVectors (certificate : ∀ (qs : List W868.FiveWord.Column)
    (a b c ab ac bc : Bool), W868.FiveWord.words qs ≠ W868.FiveWord.signed a b c ab ac bc)
    {o a b c : Vertex}
    (oa : PositiveVector o a ∨ PositiveVector a o)
    (ob : PositiveVector o b ∨ PositiveVector b o)
    (oc : PositiveVector o c ∨ PositiveVector c o)
    (ab : PositiveVector a b ∨ PositiveVector b a)
    (ac : PositiveVector a c ∨ PositiveVector c a)
    (bc : PositiveVector b c ∨ PositiveVector c b) : False := by
  have directed {x y : Vertex} (adj : PositiveVector x y ∨ PositiveVector y x) :
      SignedRow x y :=
    adj.elim (fun pos => (signed_rows_of_positive pos).1) (fun neg => (signed_rows_of_positive neg).2)
  exact no_four certificate (directed oa) (directed ob) (directed oc)
    (directed ab.symm) (directed ac.symm) (directed bc.symm)

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.signed_rows_of_positive
#print axioms W868.FiveWordRamsey.no_four_positiveVectors


namespace W868.FiveWordRamsey

theorem graph_cliqueFree : graph.CliqueFree 4 := by
  by_contra bad
  obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp bad
  have edge (i j : Fin 4) (h : i ≠ j) : graph.Adj (f i) (f j) := f.toHom.map_adj h
  exact no_four_positiveVectors W868.FiveWord.no_tetrahedron
    (edge 0 1 (by decide)) (edge 0 2 (by decide)) (edge 0 3 (by decide))
    (edge 1 2 (by decide)) (edge 1 3 (by decide)) (edge 2 3 (by decide))

/-- A single K₄-free Cayley graph has a countable triangle-free cover,
but every finite edge colouring contains a monochromatic triangle. -/
theorem sharp_palette_gap :
    graph.CliqueFree 4 ∧ Erdos595.IsCountableUnionOfTriangleFree graph ∧
    ∀ (K : Type) [Finite K] (paint : Sym2 Vertex → K),
      ∃ x y z, graph.Adj x y ∧ graph.Adj y z ∧ graph.Adj x z ∧
        paint s(x,y) = paint s(y,z) ∧ paint s(y,z) = paint s(x,z) :=
  ⟨graph_cliqueFree,graph_countably_coverable,fun _ _ => graph_finite_ramsey⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.sharp_palette_gap


namespace W868.FiveWordRamsey

open Set

def InBox (n : ℕ) (x : Vertex) : Prop := x.support ⊆ Finset.range n

abbrev Box (n : ℕ) := {x : Vertex // InBox n x}

instance (n : ℕ) : Finite (Box n) :=
  Finite.of_injective (fun x : Box n => (fun i : Fin n => x.val i)) (by
    intro x y eq
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    by_cases lt : i < n
    · exact congrFun eq ⟨i,lt⟩
    · have zero (z : Box n) : z.val i = 0 := Finsupp.notMem_support_iff.mp
        (fun hi => lt (Finset.mem_range.mp (z.property hi)))
      rw [zero x,zero y])

private abbrev Triple := Vertex × Vertex × Vertex

private def Fits (n : ℕ) (t : Triple) : Prop :=
  InBox n t.1 ∧ InBox n t.2.1 ∧ InBox n t.2.2 ∧
  graph.Adj t.1 t.2.1 ∧ graph.Adj t.2.1 t.2.2 ∧ graph.Adj t.1 t.2.2

private def mono {K : Type} (t : Triple) (p : Sym2 Vertex → K) : Prop :=
  p s(t.1,t.2.1) = p s(t.2.1,t.2.2) ∧ p s(t.2.1,t.2.2) = p s(t.1,t.2.2)

/-- One finite initial box works uniformly for all colourings with the same finite palette. -/
private theorem uniform_box (K : Type) [Finite K] :
    ∃ n : ℕ, ∀ p : Sym2 Vertex → K, ∃ t : Triple, Fits n t ∧ mono t p := by
  classical
  let _ : TopologicalSpace K := ⊥
  let _ : DiscreteTopology K := ⟨rfl⟩
  let U (n : ℕ) : Set (Sym2 Vertex → K) := ⋃ t : {t : Triple // Fits n t}, {p | mono t.val p}
  have openEq (a b : Sym2 Vertex) : IsOpen {p : Sym2 Vertex → K | p a = p b} := by
    change IsOpen ((fun f : Sym2 Vertex → K => (f a,f b)) ⁻¹' {v : K × K | v.1 = v.2})
    exact (isOpen_discrete {v : K × K | v.1 = v.2}).preimage
      ((continuous_apply a).prodMk (continuous_apply b))
  have opened (n : ℕ) : IsOpen (U n) :=
    isOpen_iUnion fun t => (openEq _ _).inter (openEq _ _)
  have covered : univ ⊆ ⋃ n, U n := by
    intro p _
    obtain ⟨x,y,z,xy,yz,xz,a,b⟩ := graph_finite_ramsey p
    obtain ⟨n,block⟩ := Finset.exists_nat_subset_range (x.support ∪ y.support ∪ z.support)
    have bx : InBox n x := fun _ hi => block (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    have by' : InBox n y := fun _ hi => block (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
    have bz : InBox n z := fun _ hi => block (Finset.mem_union_right _ hi)
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr
      ⟨⟨(x,y,z),bx,by',bz,xy,yz,xz⟩,a,b⟩⟩
  have monotoneU {n m : ℕ} (nm : n ≤ m) : U n ⊆ U m := by
    intro p hp
    obtain ⟨⟨t,bx,by',bz,xy,yz,xz⟩,h⟩ := mem_iUnion.mp hp
    have larger {v : Vertex} (hv : InBox n v) : InBox m v := hv.trans (Finset.range_mono nm)
    exact mem_iUnion.mpr ⟨⟨t,larger bx,larger by',larger bz,xy,yz,xz⟩,h⟩
  obtain ⟨n,all⟩ := isCompact_univ.elim_directed_cover U opened covered
    (fun n m => ⟨max n m,monotoneU (le_max_left n m),monotoneU (le_max_right n m)⟩)
  refine ⟨n,fun p => ?_⟩
  obtain ⟨t,h⟩ := mem_iUnion.mp (all (mem_univ p))
  exact ⟨t.val,t.property,h⟩

/-- In the induced subgraph on a finite ternary box, every colouring by this
palette has a monochromatic triangle, even when defined solely on the box. -/
theorem finite_box_ramsey (K : Type) [Finite K] :
    ∃ n : ℕ, ∀ p : Sym2 (Box n) → K, ∃ x y z : Box n,
      graph.Adj x.val y.val ∧ graph.Adj y.val z.val ∧ graph.Adj x.val z.val ∧
      p s(x,y) = p s(y,z) ∧ p s(y,z) = p s(x,z) := by
  classical
  obtain ⟨n,h⟩ := uniform_box K
  let retract (x : Vertex) : Box n := if hx : InBox n x then ⟨x,hx⟩ else ⟨0,by simp [InBox]⟩
  have val {x : Vertex} (hx : InBox n x) : (retract x).val = x := by simp [retract,hx]
  refine ⟨n,fun p => ?_⟩
  obtain ⟨⟨x,y,z⟩,⟨bx,by',bz,xy,yz,xz⟩,a,b⟩ :=
    h (fun edge => p (Sym2.map retract edge))
  refine ⟨retract x,retract y,retract z,?_,?_,?_,a,b⟩
  · simpa only [val bx,val by'] using xy
  · simpa only [val by',val bz] using yz
  · simpa only [val bx,val bz] using xz

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.finite_box_ramsey


namespace W868.ReducedGraphs

open Filter

variable {I : Type*} {V : I → Type*}

noncomputable def representative (D : Filter I) (x : D.Product V) : ∀ i, V i :=
  @Quotient.out _ (D.productSetoid V) x

theorem representative_class (D : Filter I) (x : ∀ i, V i) :
    ∀ᶠ i in D, representative D (x : D.Product V) i = x i :=
  @Quotient.exact _ (D.productSetoid V) _ _ (Quotient.out_eq _)

/-- The ordinary reduced product of graphs over a proper filter. -/
noncomputable def reduced (D : Filter I) [D.NeBot] (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (D.Product V) where
  Adj x y := ∀ᶠ i in D, (G i).Adj (representative D x i) (representative D y i)
  symm := ⟨fun _ _ h => h.mono (fun _ edge => edge.symm)⟩
  loopless := ⟨fun _ h => let ⟨_,bad⟩ := h.exists; bad.ne rfl⟩

theorem finite_value {K : Type*} [Finite K] (U : Ultrafilter I) (p : I → K) :
    ∃ k, ∀ᶠ i in U, p i = k := by
  obtain ⟨k,eq⟩ := Ultrafilter.eq_pure_of_finite (U.map p)
  refine ⟨k,?_⟩
  change ∀ᶠ v in ((U.map p : Ultrafilter K) : Filter K), v = k
  rw [eq]
  exact rfl

/-- A D-large family of sections and a U-large family of retractions induce
a genuine graph retraction on D-equivalence classes when the target is finite. -/
theorem finite_retract {K : Type*} [Finite K] (D : Filter I) [D.NeBot]
    (U : Ultrafilter I) (extend : (U : Filter I) ≤ D)
    (G : ∀ i, SimpleGraph (V i)) (H : SimpleGraph K)
    (s : K → ∀ i, V i) (p : ∀ i, V i → K)
    (edgeUp : ∀ x y, H.Adj x y → ∀ᶠ i in D, (G i).Adj (s x i) (s y i))
    (edgeDown : ∀ᶠ i in U, ∀ x y, (G i).Adj x y → H.Adj (p i x) (p i y))
    (identity : ∀ x, ∀ᶠ i in U, p i (s x i) = x) :
    ∃ sectionMap : H →g reduced D G, ∃ projection : reduced D G →g H,
      Function.LeftInverse projection sectionMap := by
  classical
  let sect (x : K) : D.Product V := (s x : D.Product V)
  let project (x : D.Product V) := (finite_value U (fun i => p i (representative D x i))).choose
  have limit (x : D.Product V) : ∀ᶠ i in U, p i (representative D x i) = project x :=
    (finite_value U _).choose_spec
  have up {x y : K} (edge : H.Adj x y) : (reduced D G).Adj (sect x) (sect y) := by
    filter_upwards [representative_class D (s x),representative_class D (s y),edgeUp x y edge]
      with i hx hy h
    simpa only [sect,hx,hy] using h
  have down {x y : D.Product V} (edge : (reduced D G).Adj x y) : H.Adj (project x) (project y) := by
    have ae : ∀ᶠ i in U, (G i).Adj (representative D x i) (representative D y i) :=
      Filter.Eventually.filter_mono extend edge
    obtain ⟨i,hi,hj,hk,hl⟩ := (ae.and (edgeDown.and ((limit x).and (limit y)))).exists
    exact hk ▸ hl ▸ hj _ _ hi
  refine ⟨⟨sect,fun h => up h⟩,⟨project,fun h => down h⟩,?_⟩
  intro x
  have ae := Filter.Eventually.filter_mono extend (representative_class D (s x))
  obtain ⟨i,hx,hu,hv⟩ := (ae.and ((identity x).and (limit (sect x)))).exists
  change project (sect x) = x
  rw [← hv]
  change p i (representative D (s x : D.Product V) i) = x
  rw [hx,hu]

end W868.ReducedGraphs

#print axioms W868.ReducedGraphs.finite_retract


namespace W868.FiveWordRamsey

open Filter W868.ReducedGraphs

def boxGraph (n : ℕ) : SimpleGraph (Box n) := graph.induce {x | InBox n x}

private def zeroBox (n : ℕ) : Box n := ⟨0,by simp [InBox]⟩

private noncomputable def intoBox (n : ℕ) (v : Vertex) : Box n := by
  classical
  exact if h : InBox n v then ⟨v,h⟩ else zeroBox n

private theorem intoBox_val {n : ℕ} {v : Vertex} (h : InBox n v) :
    (intoBox n v).val = v := by simp [intoBox,h]

private theorem intoBox_edge {m n : ℕ} (mn : m ≤ n) {x y : Box m} (h : (boxGraph m).Adj x y) :
    (boxGraph n).Adj (intoBox n x.val) (intoBox n y.val) := by
  change graph.Adj (intoBox n x.val).val (intoBox n y.val).val
  rw [intoBox_val (x.property.trans (Finset.range_mono mn)),
      intoBox_val (y.property.trans (Finset.range_mono mn))]
  exact h

theorem dimensions_eventually_large {I : Type*} (D : Filter I) (dim : I → ℕ) (m : ℕ)
    (smaller : ∀ k < m, ¬ ∃ᶠ i in D, dim i = k) : ∀ᶠ i in D, m ≤ dim i := by
  have avoid : ∀ᶠ i in D, ∀ k : Fin m, dim i ≠ k :=
    eventually_all.mpr (fun k => not_frequently.mp (smaller k k.isLt))
  filter_upwards [avoid] with i hi
  exact Nat.le_of_not_gt (fun lt => hi ⟨dim i,lt⟩ rfl)

/-- The least positive dimension fibre is literally a graph retract of the
ordinary D-reduced product, even if that fibre does not itself belong to D. -/
theorem least_fibre_retraction {I : Type*} (D : Filter I) [D.NeBot] (dim : I → ℕ) (m : ℕ)
    (positive : ∃ᶠ i in D, dim i = m) (smaller : ∀ k < m, ¬ ∃ᶠ i in D, dim i = k) :
    ∃ s : boxGraph m →g reduced D (fun i => boxGraph (dim i)),
    ∃ p : reduced D (fun i => boxGraph (dim i)) →g boxGraph m, Function.LeftInverse p s := by
  classical
  let fibre := {i | dim i = m}
  have proper : (D ⊓ Filter.principal fibre).NeBot := frequently_iff_neBot.mp positive
  obtain ⟨U,le⟩ := Filter.exists_ultrafilter_iff.mpr proper
  have onFibre : ∀ᶠ i in U, dim i = m := le_principal_iff.mp (le.trans inf_le_right)
  apply finite_retract D U (le.trans inf_le_left) (fun i => boxGraph (dim i)) (boxGraph m)
    (fun x i => intoBox (dim i) x.val) (fun _ x => intoBox m x.val)
  · intro x y edge
    exact (dimensions_eventually_large D dim m smaller).mono (fun _ hi => intoBox_edge hi edge)
  · filter_upwards [onFibre] with i eq
    intro x y edge
    exact intoBox_edge (show dim i ≤ m by rw [eq]) edge
  · intro x
    filter_upwards [onFibre] with i eq
    apply Subtype.ext
    have inside : InBox (dim i) x.val := eq.symm ▸ x.property
    rw [intoBox_val inside,intoBox_val x.property]

/-- If the dimensions tend to infinity along D, every finite palette already
fails on a fixed box embedded in the reduced product. -/
theorem unbounded_product_finite_ramsey {I : Type*} (D : Filter I) [D.NeBot] (dim : I → ℕ)
    (unbounded : ∀ k, ¬ ∃ᶠ i in D, dim i = k) (K : Type) [Finite K]
    (paint : Sym2 (D.Product (fun i => Box (dim i))) → K) :
    ∃ x y z, (reduced D (fun i => boxGraph (dim i))).Adj x y ∧
      (reduced D (fun i => boxGraph (dim i))).Adj y z ∧
      (reduced D (fun i => boxGraph (dim i))).Adj x z ∧
      paint s(x,y) = paint s(y,z) ∧ paint s(y,z) = paint s(x,z) := by
  obtain ⟨m,h⟩ := finite_box_ramsey K
  let s (x : Box m) (i : I) := intoBox (dim i) x.val
  let lift (x : Box m) : D.Product (fun i => Box (dim i)) := (s x : D.Product _)
  have edge {x y : Box m} (a : (boxGraph m).Adj x y) :
      (reduced D (fun i => boxGraph (dim i))).Adj (lift x) (lift y) := by
    have large := dimensions_eventually_large D dim m (fun k _ => unbounded k)
    filter_upwards [large,representative_class D (s x),representative_class D (s y)] with i hi hx hy
    simpa only [lift,hx,hy,s] using (intoBox_edge hi a)
  obtain ⟨x,y,z,xy,yz,xz,c,d⟩ := h (fun e => paint (Sym2.map lift e))
  exact ⟨lift x,lift y,lift z,edge xy,edge yz,edge xz,c,d⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.least_fibre_retraction
#print axioms W868.FiveWordRamsey.unbounded_product_finite_ramsey


open Filter

namespace W868.UltrafilterSupport

variable {I : Type*}

private theorem hasRepresentative (U : Ultrafilter I) (q : Germ (U : Filter I) ℕ) :
    ∃ f : I → ℕ, Germ.ofFun f = q :=
  Germ.inductionOn q (fun f => ⟨f,rfl⟩)

noncomputable def coordRep (U : Ultrafilter I) (q : Germ (U : Filter I) ℕ) : I → ℕ :=
  (hasRepresentative U q).choose

theorem ofFun_coordRep (U : Ultrafilter I) (q : Germ (U : Filter I) ℕ) :
    Germ.ofFun (coordRep U q) = q := (hasRepresentative U q).choose_spec

theorem coordRep_ofFun (U : Ultrafilter I) (f : I → ℕ) :
    coordRep U (Germ.ofFun f) =ᶠ[(U : Filter I)] f :=
  Germ.coe_eq.mp (ofFun_coordRep U (Germ.ofFun f))

/-- The coordinate germs in an eventually n-element support form an n-element set. -/
theorem finite_support (U : Ultrafilter I) (F : I → Finset ℕ) (n : ℕ)
    (h : ∀ᶠ i in (U : Filter I), (F i).card = n) :
    ∃ S : Finset (Germ (U : Filter I) ℕ), S.card = n ∧
      ∀ q, q ∈ S ↔ ∀ᶠ i in (U : Filter I), coordRep U q i ∈ F i := by
  classical
  let entry (k : Fin n) (i : I) : ℕ :=
    if hi : (F i).card = n then ((F i).orderIsoOfFin hi k).val else 0
  have entry_good (k : Fin n) (i : I) (hi : (F i).card = n) :
      entry k i = ((F i).orderIsoOfFin hi k).val := by
    dsimp only [entry]
    split
    · rfl
    · rename_i bad
      exact (bad hi).elim
  let toGerm (k : Fin n) : Germ (U : Filter I) ℕ := Germ.ofFun (entry k)
  have injective : Function.Injective toGerm := by
    intro j k eq
    have he : entry j =ᶠ[(U : Filter I)] entry k := Germ.coe_eq.mp eq
    obtain ⟨i,hi,hjk⟩ := (h.and he).exists
    apply ((F i).orderIsoOfFin hi).injective
    apply Subtype.ext
    simpa only [entry_good j i hi, entry_good k i hi] using hjk
  let emb : Fin n ↪ Germ (U : Filter I) ℕ := ⟨toGerm, injective⟩
  refine ⟨Finset.univ.map emb, by simp, ?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hq
    have he : coordRep U (emb k) =ᶠ[(U : Filter I)] entry k := coordRep_ofFun U (entry k)
    exact (h.and he).mono fun i ⟨hi,hk⟩ => by
      rw [hk, entry_good k i hi]
      exact ((F i).orderIsoOfFin hi k).property
  · intro hq
    have existsSlot : ∀ᶠ i in (U : Filter I), ∃ k : Fin n, entry k i = coordRep U q i :=
      (h.and hq).mono fun i ⟨hi,hm⟩ => by
        let x : F i := ⟨coordRep U q i, hm⟩
        refine ⟨((F i).orderIsoOfFin hi).symm x, ?_⟩
        rw [entry_good _ i hi]
        exact congrArg Subtype.val (((F i).orderIsoOfFin hi).apply_symm_apply x)
    obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp existsSlot
    refine Finset.mem_map.mpr ⟨k, Finset.mem_univ _, ?_⟩
    exact (Germ.coe_eq.mpr hk).trans (ofFun_coordRep U q)

end W868.UltrafilterSupport

#print axioms W868.UltrafilterSupport.coordRep_ofFun
#print axioms W868.UltrafilterSupport.finite_support


namespace W868.OddSupport

/-- Infinitely supported records may be used as vertices. Finite odd
disagreement on every edge suffices: choose an origin separately in each
equivalence class modulo finite disagreement. -/
theorem cover_of_finite_odd_disagreement {X J D : Type*} [AddGroup D] [Countable D]
    (G : SimpleGraph X) (v : X → J → D)
    (edge : ∀ x y, G.Adj x y → ∃ s : Finset J, Odd s.card ∧
      ∀ j, j ∈ s ↔ v x j ≠ v y j) : Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let diff (x y : X) : Set J := {j | v x j ≠ v y j}
  let near : Setoid X := {
    r := fun x y => (diff x y).Finite
    iseqv := ⟨fun x => by simp [diff],fun {x y} h => by simpa [diff,ne_comm] using h,
      fun {x y z} h k => (h.union k).subset (by
        intro j hj
        by_cases changed : v x j = v y j
        · exact Or.inr (fun eq => hj (changed.trans eq))
        · exact Or.inl changed)⟩ }
  let root (x : X) : X := Quotient.out (Quotient.mk near x)
  have nearRoot (x : X) : (diff x (root x)).Finite :=
    near.symm (@Quotient.exact _ near _ _ (Quotient.out_eq (Quotient.mk near x)))
  let record (x : X) : J →₀ D := ⟨(nearRoot x).toFinset,fun j => v x j-v (root x) j,
    fun j => by simp [diff,sub_eq_zero]⟩
  apply cover_of_odd_difference G record
  intro x y xy
  obtain ⟨s,odd,hs⟩ := edge x y xy
  have related : (diff x y).Finite := s.finite_toSet.subset (fun j hj => (hs j).mpr hj)
  have same : root x = root y := congrArg Quotient.out (@Quotient.sound _ near x y related)
  have support : (record x - record y).support = s := by
    ext j
    rw [Finsupp.mem_support_iff,Finsupp.sub_apply,hs]
    change (v x j-v (root x) j) - (v y j-v (root y) j) ≠ 0 ↔ v x j ≠ v y j
    simp [same,sub_eq_zero]
  rw [support]
  exact odd

end W868.OddSupport

#print axioms W868.OddSupport.cover_of_finite_odd_disagreement


namespace W868.ReducedGraphs

open Filter W868.UltrafilterSupport

/-- A reduced product of graphs over a finite coefficient group has a countable
triangle-free edge cover whenever the factors' edges have uniformly bounded
odd support. The proper filter and the number of factors are arbitrary. -/
theorem reduced_odd_support_cover {I C : Type*} {V : I → Type*} [AddGroup C] [Finite C]
    (F : Filter I) [F.NeBot] (G : ∀ i, SimpleGraph (V i)) (v : ∀ i, V i → ℕ →₀ C)
    (bound : ℕ) (edges : ∀ i x y, (G i).Adj x y →
      Odd (v i x-v i y).support.card ∧ (v i x-v i y).support.card ≤ bound) :
    Erdos595.IsCountableUnionOfTriangleFree (reduced F G) := by
  classical
  obtain ⟨U,extend⟩ := Ultrafilter.exists_le F
  let J := Germ (U : Filter I) ℕ
  let sample (x : F.Product V) (q : J) (i : I) := v i (representative F x i) (coordRep U q i)
  let value (x : F.Product V) (q : J) := (finite_value U (sample x q)).choose
  have limit (x : F.Product V) (q : J) : ∀ᶠ i in U, sample x q i = value x q :=
    (finite_value U _).choose_spec
  apply W868.OddSupport.cover_of_finite_odd_disagreement (reduced F G) value
  intro x y xy
  let changed (i : I) := (v i (representative F x i) - v i (representative F y i)).support
  have edgeU : ∀ᶠ i in U, (G i).Adj (representative F x i) (representative F y i) :=
    Filter.Eventually.filter_mono extend xy
  have good : ∀ᶠ i in U, Odd (changed i).card ∧ (changed i).card ≤ bound :=
    edgeU.mono (fun i hi => edges i _ _ hi)
  let size (i : I) : Fin (bound+1) := ⟨min (changed i).card bound,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  obtain ⟨r,stable⟩ := finite_value U size
  have exactSize : ∀ᶠ i in U, (changed i).card = r.val := by
    filter_upwards [good,stable] with i hi eq
    simpa only [size,Nat.min_eq_left hi.2] using congrArg Fin.val eq
  obtain ⟨i,hOdd,eq⟩ := (good.and exactSize).exists
  have odd : Odd r.val := eq ▸ hOdd.1
  obtain ⟨s,card,mem⟩ := finite_support U changed r.val exactSize
  refine ⟨s,by simpa only [card] using odd,?_⟩
  intro q
  have test (i : I) : coordRep U q i ∈ changed i ↔ sample x q i ≠ sample y q i := by
    simp [changed,sample,Finsupp.mem_support_iff,Finsupp.sub_apply,sub_eq_zero]
  rw [mem]
  constructor
  · intro there same
    obtain ⟨i,hi,hx,hy⟩ := (there.and ((limit x q).and (limit y q))).exists
    exact (test i).mp hi (hx.trans (same.trans hy.symm))
  · intro different
    filter_upwards [limit x q,limit y q] with i hx hy
    exact (test i).mpr (fun eq => different (hx.symm.trans (eq.trans hy)))

end W868.ReducedGraphs

#print axioms W868.ReducedGraphs.reduced_odd_support_cover


namespace W868.FiveWordRamsey

open W868.ReducedGraphs

/-- Even for filters without a countable transversal, the finite-box
construction always has an external countable triangle-free cover. -/
theorem product_countably_coverable {I : Type*} (F : Filter I) [F.NeBot] (dim : I → ℕ) :
    Erdos595.IsCountableUnionOfTriangleFree (reduced F (fun i => boxGraph (dim i))) := by
  apply reduced_odd_support_cover F (fun i => boxGraph (dim i)) (fun _ x => x.val) 5
  intro i x y edge
  have rev : (x.val-y.val).support = (y.val-x.val).support := by
    ext j
    simp [Finsupp.mem_support_iff,Finsupp.sub_apply,sub_eq_zero,ne_comm]
  change PositiveVector x.val y.val ∨ PositiveVector y.val x.val at edge
  rcases edge with h | h
  · rw [positive_support_card h]
    decide
  · rw [rev,positive_support_card h]
    decide

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.product_countably_coverable


namespace W868.ReducedGraphs

open Filter

theorem reduced_cliqueFree {I : Type*} {V : I → Type*} (D : Filter I) [D.NeBot]
    (G : ∀ i, SimpleGraph (V i)) (n : ℕ) (free : ∀ i, (G i).CliqueFree n) :
    (reduced D G).CliqueFree n := by
  classical
  by_contra bad
  obtain ⟨copy⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained n).mp bad
  have one (a b : Fin n) : ∀ᶠ i in D, a ≠ b →
      (G i).Adj (representative D (copy a) i) (representative D (copy b) i) := by
    by_cases eq : a=b
    · exact Filter.Eventually.of_forall (fun _ h => (h eq).elim)
    · exact (copy.toHom.map_adj eq).mono (fun _ hi _ => hi)
  have all : ∀ᶠ i in D, ∀ a b : Fin n, a ≠ b →
      (G i).Adj (representative D (copy a) i) (representative D (copy b) i) :=
    eventually_all.mpr (fun a => eventually_all.mpr (one a))
  obtain ⟨i,hi⟩ := all.exists
  let f : SimpleGraph.completeGraph (Fin n) →g G i :=
    ⟨fun a => representative D (copy a) i,fun {a b} h => hi a b h⟩
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    exact (hi a b ne).ne eq
  exact (SimpleGraph.not_cliqueFree_iff_top_isContained n).mpr ⟨f.toCopy inj⟩ (free i)

end W868.ReducedGraphs

#print axioms W868.ReducedGraphs.reduced_cliqueFree


namespace W868.FiveWordRamsey

open Filter W868.ReducedGraphs

theorem boxGraph_cliqueFree (n : ℕ) : (boxGraph n).CliqueFree 4 := by
  by_contra bad
  obtain ⟨copy⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp bad
  exact no_four_positiveVectors W868.FiveWord.no_tetrahedron
    (copy.toHom.map_adj (show (0 : Fin 4) ≠ 1 by decide))
    (copy.toHom.map_adj (show (0 : Fin 4) ≠ 2 by decide))
    (copy.toHom.map_adj (show (0 : Fin 4) ≠ 3 by decide))
    (copy.toHom.map_adj (show (1 : Fin 4) ≠ 2 by decide))
    (copy.toHom.map_adj (show (1 : Fin 4) ≠ 3 by decide))
    (copy.toHom.map_adj (show (2 : Fin 4) ≠ 3 by decide))

/-- Arbitrarily large reduced products of the finite Ramsey boxes still
have exactly a countable triangle-avoiding palette when their dimensions
escape every fixed value along the proper filter. -/
theorem unbounded_reduced_product_gap {I : Type*} (F : Filter I) [F.NeBot] (dim : I → ℕ)
    (escape : ∀ n, ¬ ∃ᶠ i in F, dim i = n) :
    let R := reduced F (fun i => boxGraph (dim i))
    R.CliqueFree 4 ∧ Erdos595.IsCountableUnionOfTriangleFree R ∧
    ∀ (K : Type) [Finite K] (paint : Sym2 (F.Product (fun i => Box (dim i))) → K),
      ∃ x y z, R.Adj x y ∧ R.Adj y z ∧ R.Adj x z ∧
        paint s(x,y) = paint s(y,z) ∧ paint s(y,z) = paint s(x,z) :=
  ⟨reduced_cliqueFree F _ 4 (fun i => boxGraph_cliqueFree (dim i)),
    product_countably_coverable F dim,fun K _ p => unbounded_product_finite_ramsey F dim escape K p⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.unbounded_reduced_product_gap
