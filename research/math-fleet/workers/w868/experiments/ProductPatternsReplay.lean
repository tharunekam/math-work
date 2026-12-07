import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace Erdos595
open SimpleGraph
def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i
end Erdos595

namespace Erdos595Research.TupleType

open SimpleGraph

variable {X L : Type*} [LinearOrder X] [LinearOrder L] {k : ℕ}

abbrev Pattern (k : ℕ) := Fin k → Fin k → Bool × Bool

def pairType (v : X → Fin k → L) (a b : X) : Pattern k :=
  fun i j => (decide (v a i ≤ v b j), decide (v b j ≤ v a i))

private theorem iffOfDecide {p q : Prop} [Decidable p] [Decidable q]
    (h : decide p = decide q) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

omit [LinearOrder X] in
private theorem signs {v : X → Fin k → L} {a b c d : X}
    (h : pairType v a b = pairType v c d) (i j : Fin k) :
    (v a i ≤ v b j ↔ v c i ≤ v d j) ∧ (v b j ≤ v a i ↔ v d j ≤ v c i) := by
  have e := congrFun (congrFun h i) j
  exact ⟨iffOfDecide (congrArg Prod.fst e), iffOfDecide (congrArg Prod.snd e)⟩

private theorem betweenSigns {a d b c : L}
    (s : (a ≤ d ↔ d ≤ b) ∧ (d ≤ a ↔ b ≤ d))
    (t : (a ≤ c ↔ b ≤ c) ∧ (c ≤ a ↔ c ≤ b)) :
    (d ≤ c ↔ a ≤ c) ∧ (c ≤ d ↔ c ≤ a) := by
  rcases le_total a d with ad | da
  · have db := s.1.mp ad
    exact ⟨⟨fun dc => ad.trans dc, fun ac => db.trans (t.1.mp ac)⟩,
      ⟨fun cd => t.2.mpr (cd.trans db), fun ca => ca.trans ad⟩⟩
  · have bd := s.2.mp da
    exact ⟨⟨fun dc => t.1.mpr (bd.trans dc), fun ac => da.trans ac⟩,
      ⟨fun cd => cd.trans da, fun ca => (t.2.mp ca).trans bd⟩⟩

omit [LinearOrder X] in
/-- Inserting a tuple between two others does not change how its coordinates
compare to an exterior tuple when both of the exterior comparison patterns agree. -/
theorem insertion {v : X → Fin k → L} {a d b c : X}
    (inside : pairType v a d = pairType v d b)
    (outside : pairType v a c = pairType v b c) :
    pairType v d c = pairType v a c := by
  funext i j
  have s := betweenSigns (signs inside i i) (signs outside i j)
  simp only [pairType, propext s.1, propext s.2]

def hasMiddle (v : X → Fin k → L) (a b : X) : Prop :=
  ∃ d, a < d ∧ d < b ∧ pairType v a d = pairType v a b ∧
    pairType v d b = pairType v a b

omit [LinearOrder X] in
private theorem forbidFour {G : SimpleGraph X} (hG : G.CliqueFree 4) {a b c d : X}
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  let v : Fin 4 → X := ![a,b,c,d]
  have adj (i j : Fin 4) (ne : i ≠ j) : G.Adj (v i) (v j) := by
    have ba := ab.symm
    have ca := ac.symm
    have da := ad.symm
    have cb := bc.symm
    have db := bd.symm
    have dc := cd.symm
    fin_cases i <;> fin_cases j <;> simp_all [v]
  let h : completeGraph (Fin 4) →g G := ⟨v, fun {i j} ne => adj i j ne⟩
  have inj : Function.Injective v := fun i j e => by
    by_contra ne
    exact (adj i j ne).ne e
  exact ((SimpleGraph.not_cliqueFree_iff_top_isContained 4).mpr ⟨h.toCopy inj⟩) hG

/-- A finite palette for every K₄-free graph on an arbitrary family of tuples
whose edge relation depends only on its oriented pair pattern. Neither
injectivity of the tuple map nor closure of the family under embeddings is needed. -/
theorem avoidingColour (v : X → Fin k → L) (G : SimpleGraph X) (free : G.CliqueFree 4)
    (invariant : ∀ a b c d : X, a < b → c < d →
      pairType v a b = pairType v c d → G.Adj a b → G.Adj c d) :
    ∃ paint : X → X → Pattern k × Bool, ∀ a b c : X, a < b → b < c →
      G.Adj a b → G.Adj b c → G.Adj a c →
      ¬(paint a b = paint b c ∧ paint a b = paint a c) := by
  classical
  let paint (a b : X) : Pattern k × Bool := (pairType v a b, decide (hasMiddle v a b))
  refine ⟨paint, ?_⟩
  intro a b c ab bc Gab Gbc Gac equal
  have p : pairType v a b = pairType v b c := congrArg Prod.fst equal.1
  have q : pairType v a b = pairType v a c := congrArg Prod.fst equal.2
  have middleAC : hasMiddle v a c := ⟨b, ab, bc, q, p.symm.trans q⟩
  have middleAB : hasMiddle v a b :=
    (iffOfDecide (congrArg Prod.snd equal.2)).mpr middleAC
  obtain ⟨d,ad,db,u,w⟩ := middleAB
  have dc := insertion (u.trans w.symm) (q.symm.trans p)
  exact forbidFour free (invariant a b a d ab ad u.symm Gab) Gab Gac
    (invariant a b d b ab db w.symm Gab)
    (invariant a c d c (ab.trans bc) (db.trans bc) dc.symm Gac) Gbc

/-- The order-type construction always lies on the coverable side of the
exact covering predicate in Erdős 595, even for a proper induced subfamily. -/
theorem countableCover (v : X → Fin k → L) (G : SimpleGraph X) (free : G.CliqueFree 4)
    (invariant : ∀ a b c d : X, a < b → c < d →
      pairType v a b = pairType v c d → G.Adj a b → G.Adj c d) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨paint,avoid⟩ := avoidingColour v G free invariant
  let enc := Fintype.equivFin (Pattern k × Bool)
  let layer (a b : X) : ℕ := (enc (paint (min a b) (max a b))).val
  have symLayer (a b : X) : layer b a = layer a b := by
    dsimp [layer]
    rw [min_comm b a, max_comm b a]
  let H (n : ℕ) : SimpleGraph X := {
    Adj := fun a b => G.Adj a b ∧ layer a b = n
    symm := ⟨fun {a b} h => ⟨h.1.symm, (symLayer a b).trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro n t ht
    have impossible {a b c : X} (ab : a < b) (bc : b < c)
        (u : (H n).Adj a b) (w : (H n).Adj b c) (f : (H n).Adj a c) : False := by
      have num {i j : X} (ij : i < j) (h : (H n).Adj i j) :
          (enc (paint i j)).val = n := by
        simpa only [layer, min_eq_left ij.le, max_eq_right ij.le] using h.2
      exact avoid a b c ab bc u.1 w.1 f.1
        ⟨enc.injective (Fin.ext ((num ab u).trans (num bc w).symm)),
         enc.injective (Fin.ext ((num ab u).trans (num (ab.trans bc) f).symm))⟩
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    rcases lt_or_gt_of_ne xy.ne with hxy | hyx
    · rcases lt_or_gt_of_ne yz.ne with hyz | hzy
      · exact impossible hxy hyz xy yz xz
      · rcases lt_or_gt_of_ne xz.ne with hxz | hzx
        · exact impossible hxz hzy xz yz.symm xy
        · exact impossible hzx hxy xz.symm xy yz.symm
    · rcases lt_or_gt_of_ne xz.ne with hxz | hzx
      · exact impossible hyx hxz xy.symm xz yz
      · rcases lt_or_gt_of_ne yz.ne with hyz | hzy
        · exact impossible hyz hzx yz xz.symm xy.symm
        · exact impossible hzy hyx yz.symm xy.symm xz.symm
  · ext a b
    rw [SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨layer a b,h,rfl⟩, fun ⟨_,h⟩ => h.1⟩

end Erdos595Research.TupleType

#print axioms Erdos595Research.TupleType.insertion
#print axioms Erdos595Research.TupleType.avoidingColour
#print axioms Erdos595Research.TupleType.countableCover

set_option autoImplicit false
set_option warningAsError true

namespace W868.ProductPatterns

open SimpleGraph

universe u v w
variable {A : Type u} {P : Type v}

/-- Four entries are allowed to repeat. That is essential at coordinates on
which four distinct product vertices take the same value. -/
def Four (t : A → A → P) (p : P) : Prop :=
  ∃ a b c d, t a b = p ∧ t a c = p ∧ t a d = p ∧
    t b c = p ∧ t b d = p ∧ t c d = p

def Middle (t : A → A → P) (a b : A) : Prop :=
  ∃ d, t a d = t a b ∧ t d b = t a b

def Inserts (t : A → A → P) : Prop :=
  ∀ a d b c, t a d = t d b → t a c = t b c → t d c = t a c

/-- A middle on the short side of a homogeneous triangle produces four
entries with the same ordered pair pattern. -/
theorem four_of_middle {t : A → A → P} (ins : Inserts t) {a b c : A}
    (p : t a b = t b c) (q : t a b = t a c)
    (middle : Middle t a b) : Four t (t a b) := by
  obtain ⟨d,ad,db⟩ := middle
  have dc := ins a d b c (ad.trans db.symm) (q.symm.trans p)
  exact ⟨a,d,b,c,ad,rfl,q.symm,db,dc.trans q.symm,p.symm⟩

variable {X : ℕ → Type u} {Y : Type v}
abbrev code (t : ∀ i, X i → X i → ℕ) (a b : (i : ℕ) → X i) : ℕ → ℕ :=
  fun i => t i (a i) (b i)

/-- A homogeneous four-tuple in every factor assembles in the full product.
No definability hypothesis is imposed on the set of accepted patterns. -/
theorem blocking_coordinate (t : ∀ i, X i → X i → ℕ)
    (coord : Y ≃ ((i : ℕ) → X i)) (G : SimpleGraph Y) (free : G.CliqueFree 4)
    (inv : ∀ a b c d : Y, code t (coord a) (coord b) = code t (coord c) (coord d) →
      G.Adj a b → G.Adj c d) {a b : Y} (ab : G.Adj a b) :
    ∃ i, ¬ Four (t i) (t i (coord a i) (coord b i)) := by
  classical
  by_contra! all
  choose x y z w xy xz xw yz yw zw using all
  let v : Fin 4 → Y := ![coord.symm x,coord.symm y,coord.symm z,coord.symm w]
  have lift {u v : (i : ℕ) → X i} (h : ∀ i, t i (u i) (v i) = t i (coord a i) (coord b i)) :
      G.Adj (coord.symm u) (coord.symm v) := by
    apply inv a b _ _ _ ab
    simpa only [Equiv.apply_symm_apply] using (funext h).symm
  have hxy := lift xy
  have hxz := lift xz
  have hxw := lift xw
  have hyz := lift yz
  have hyw := lift yw
  have hzw := lift zw
  have pair (i j : Fin 4) (ne : i ≠ j) : G.Adj (v i) (v j) := by
    have a1 := hxy.symm
    have a2 := hxz.symm
    have a3 := hxw.symm
    have a4 := hyz.symm
    have a5 := hyw.symm
    have a6 := hzw.symm
    fin_cases i <;> fin_cases j <;> simp_all [v]
  let hom : completeGraph (Fin 4) →g G := ⟨v,fun {i j} ne => pair i j ne⟩
  have inj : Function.Injective v := fun i j e => by
    by_contra ne
    exact (pair i j ne).ne e
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy inj⟩) free

/-- Countable edge colours on the original graph, using the first
coordinate at which the edge's pattern cannot repeat on four entries. -/
theorem avoiding (t : ∀ i, X i → X i → ℕ) (ins : ∀ i, Inserts (t i))
    (coord : Y ≃ ((i : ℕ) → X i)) (G : SimpleGraph Y) (free : G.CliqueFree 4)
    (inv : ∀ a b c d : Y, code t (coord a) (coord b) = code t (coord c) (coord d) →
      G.Adj a b → G.Adj c d) :
    ∃ paint : Y → Y → ℕ, ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c →
      ¬(paint a b = paint b c ∧ paint a b = paint a c) := by
  classical
  let ix (a b : Y) := if h : G.Adj a b then
    Nat.find (blocking_coordinate t coord G free inv h) else 0
  have bad {a b : Y} (h : G.Adj a b) :
      ¬ Four (t (ix a b)) (t (ix a b) (coord a (ix a b)) (coord b (ix a b))) := by
    have ix_eq : ix a b = Nat.find (blocking_coordinate t coord G free inv h) := by
      dsimp only [ix]
      split <;> rfl
    rw [ix_eq]
    exact Nat.find_spec (blocking_coordinate t coord G free inv h)
  let data (a b : Y) (i : ℕ) : ℕ × Bool :=
    (t i (coord a i) (coord b i), decide (Middle (t i) (coord a i) (coord b i)))
  let paint (a b : Y) := Encodable.encode (ix a b, data a b (ix a b))
  refine ⟨paint,?_⟩
  intro a b c ab _ _ eq
  have eq1 : (ix a b, data a b (ix a b)) = (ix b c, data b c (ix b c)) :=
    Encodable.encode_injective eq.1
  have eq2 : (ix a b, data a b (ix a b)) = (ix a c, data a c (ix a c)) :=
    Encodable.encode_injective eq.2
  have i1 : ix a b = ix b c := congrArg Prod.fst eq1
  have i2 : ix a b = ix a c := congrArg Prod.fst eq2
  have d1 : data a b (ix a b) = data b c (ix b c) := congrArg Prod.snd eq1
  have d2 : data a b (ix a b) = data a c (ix a c) := congrArg Prod.snd eq2
  rw [← i1] at d1
  rw [← i2] at d2
  let i := ix a b
  have p : t i (coord a i) (coord b i) = t i (coord b i) (coord c i) := congrArg Prod.fst d1
  have q : t i (coord a i) (coord b i) = t i (coord a i) (coord c i) := congrArg Prod.fst d2
  have mac : Middle (t i) (coord a i) (coord c i) := ⟨coord b i,q,p.symm.trans q⟩
  have dm : decide (Middle (t i) (coord a i) (coord b i)) = decide (Middle (t i) (coord a i) (coord c i)) := congrArg Prod.snd d2
  have mab : Middle (t i) (coord a i) (coord b i) := of_decide_eq_true (dm.trans (decide_eq_true mac))
  exact bad ab (four_of_middle (ins i) p q mab)

theorem countableCover [LinearOrder Y] (t : ∀ i, X i → X i → ℕ)
    (ins : ∀ i, Inserts (t i)) (coord : Y ≃ ((i : ℕ) → X i))
    (G : SimpleGraph Y) (free : G.CliqueFree 4)
    (inv : ∀ a b c d : Y, code t (coord a) (coord b) = code t (coord c) (coord d) →
      G.Adj a b → G.Adj c d) : Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨paint,avoid⟩ := avoiding t ins coord G free inv
  let layer (a b : Y) : ℕ := paint (min a b) (max a b)
  have symLayer (a b : Y) : layer b a = layer a b := by
    dsimp [layer]
    rw [min_comm b a, max_comm b a]
  let H (n : ℕ) : SimpleGraph Y := {
    Adj := fun a b => G.Adj a b ∧ layer a b = n
    symm := ⟨fun {a b} h => ⟨h.1.symm, (symLayer a b).trans h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro n t ht
    have impossible {a b c : Y} (ab : a < b) (bc : b < c)
        (u : (H n).Adj a b) (w : (H n).Adj b c) (f : (H n).Adj a c) : False := by
      have num {i j : Y} (ij : i < j) (h : (H n).Adj i j) :
          paint i j = n := by
        simpa only [layer, min_eq_left ij.le, max_eq_right ij.le] using h.2
      exact avoid a b c u.1 w.1 f.1
        ⟨(num ab u).trans (num bc w).symm,
         (num ab u).trans (num (ab.trans bc) f).symm⟩
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    rcases lt_or_gt_of_ne xy.ne with hxy | hyx
    · rcases lt_or_gt_of_ne yz.ne with hyz | hzy
      · exact impossible hxy hyz xy yz xz
      · rcases lt_or_gt_of_ne xz.ne with hxz | hzx
        · exact impossible hxz hzy xz yz.symm xy
        · exact impossible hzx hxy xz.symm xy yz.symm
    · rcases lt_or_gt_of_ne xz.ne with hxz | hzx
      · exact impossible hyx hxz xy.symm xz yz
      · rcases lt_or_gt_of_ne yz.ne with hyz | hzy
        · exact impossible hyz hzx yz xz.symm xy.symm
        · exact impossible hzy hyx yz.symm xy.symm xz.symm
  · ext a b
    rw [SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨layer a b,h,rfl⟩, fun ⟨_,h⟩ => h.1⟩

open Erdos595Research.TupleType

theorem ordered_tuple_product [LinearOrder Y] (k : ℕ → ℕ)
    {L : ℕ → Type w} [∀ i, LinearOrder (L i)] (tuple : ∀ i, X i → Fin (k i) → L i)
    (coord : Y ≃ ((i : ℕ) → X i)) (G : SimpleGraph Y) (free : G.CliqueFree 4)
    (inv : ∀ a b c d : Y, (∀ i, pairType (tuple i) (coord a i) (coord b i) =
      pairType (tuple i) (coord c i) (coord d i)) → G.Adj a b → G.Adj c d) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let enc (i : ℕ) := Fintype.equivFin (Pattern (k i))
  let t (i : ℕ) (a b : X i) := (enc i (pairType (tuple i) a b)).val
  have recover (i : ℕ) {a b c d : X i} (eq : t i a b = t i c d) :
      pairType (tuple i) a b = pairType (tuple i) c d := (enc i).injective (Fin.ext eq)
  apply countableCover t _ coord G free
  · intro a b c d eq
    exact inv a b c d (fun i => recover i (congrFun eq i))
  · intro i a d b c h₁ h₂
    exact congrArg (fun s => (enc i s).val) (insertion (recover i h₁) (recover i h₂))

end W868.ProductPatterns

#print axioms W868.ProductPatterns.four_of_middle
#print axioms W868.ProductPatterns.blocking_coordinate
#print axioms W868.ProductPatterns.avoiding
#print axioms W868.ProductPatterns.countableCover
#print axioms W868.ProductPatterns.ordered_tuple_product
