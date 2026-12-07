import FormalConjectures.ErdosProblems.«595»
import Mathlib.Data.Nat.Pairing

/-! Ordered pair patterns of finite tuples and countable triangle-free covers. -/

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

namespace Erdos595Research.OpenTuple

open SimpleGraph Erdos595Research.TupleType

variable {X L : Type*} [LinearOrder X] [LinearOrder L]

def tuplePrefix (v : X → ℕ → L) (n : ℕ) (a : X) (i : Fin n) : L := v a i.val

/-- Each positive edge has a finite prefix certificate. The length can vary
with the edge and the condition asks nothing about nonedges. -/
def HasFiniteCertificates (v : X → ℕ → L) (G : SimpleGraph X) : Prop :=
  ∀ a b, a < b → G.Adj a b → ∃ n : ℕ, ∀ c d, c < d →
    pairType (tuplePrefix v n) c d = pairType (tuplePrefix v n) a b → G.Adj c d

/-- A countable union of countably triangle-free-coverable graphs has a
countable triangle-free cover on the same vertex set. -/
private theorem flatten {Y : Type*} (G : SimpleGraph Y) (F : ℕ → SimpleGraph Y)
    (sub : ∀ n, F n ≤ G)
    (covers : ∀ a b, G.Adj a b → ∃ n, (F n).Adj a b)
    (decompose : ∀ n, Erdos595.IsCountableUnionOfTriangleFree (F n)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  choose H free union_eq using decompose
  refine ⟨fun j => H j.unpair.1 j.unpair.2,
    fun j => free j.unpair.1 j.unpair.2, ?_⟩
  ext a b
  rw [SimpleGraph.iSup_adj]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := covers a b h
    rw [union_eq n, SimpleGraph.iSup_adj] at hn
    obtain ⟨m,hm⟩ := hn
    exact ⟨Nat.pair n m, by simpa only [Nat.unpair_pair] using hm⟩
  · rintro ⟨j,h⟩
    apply sub j.unpair.1
    rw [union_eq j.unpair.1, SimpleGraph.iSup_adj]
    exact ⟨j.unpair.2,h⟩

/-- An arbitrary induced family of countably long tuples whose edges have
positive finite certificates cannot witness Erdős 595. -/
theorem countableCover (v : X → ℕ → L) (G : SimpleGraph X) (free : G.CliqueFree 4)
    (cert : HasFiniteCertificates v G) : Erdos595.IsCountableUnionOfTriangleFree G := by
  let good (n : ℕ) (p : Pattern n) := ∀ a b : X, a < b →
    pairType (tuplePrefix v n) a b = p → G.Adj a b
  let oriented (n : ℕ) (a b : X) := a < b ∧ good n (pairType (tuplePrefix v n) a b)
  let F (n : ℕ) : SimpleGraph X := {
    Adj := fun a b => oriented n a b ∨ oriented n b a
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun a h => h.elim (fun e => (lt_irrefl a) e.1)
      (fun e => (lt_irrefl a) e.1)⟩ }
  have sub (n : ℕ) : F n ≤ G := by
    intro a b edge
    rcases edge with h | h
    · exact h.2 a b h.1 rfl
    · exact (h.2 b a h.1 rfl).symm
  apply flatten G F sub
  · intro a b edge
    rcases lt_or_gt_of_ne edge.ne with lt | lt
    · obtain ⟨n,h⟩ := cert a b lt edge
      exact ⟨n,Or.inl ⟨lt,h⟩⟩
    · obtain ⟨n,h⟩ := cert b a lt edge.symm
      exact ⟨n,Or.inr ⟨lt,h⟩⟩
  · intro n
    apply TupleType.countableCover (tuplePrefix v n) (F n) (free.anti (sub n))
    intro a b c d ab cd eq edge
    rcases edge with h | h
    · exact Or.inl ⟨cd,eq ▸ h.2⟩
    · exact False.elim (lt_asymm ab h.1)

/-- In particular the edge relation may be any countable union of conditions
on finite pair patterns. A separate predicate may be chosen at each length. -/
theorem coverOfPatternUnion (v : X → ℕ → L) (G : SimpleGraph X) (free : G.CliqueFree 4)
    (accept : (n : ℕ) → Pattern n → Prop)
    (edges : ∀ a b : X, a < b → (G.Adj a b ↔
      ∃ n : ℕ, accept n (pairType (tuplePrefix v n) a b))) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  apply countableCover v G free
  intro a b ab edge
  obtain ⟨n,h⟩ := (edges a b ab).mp edge
  refine ⟨n,fun c d cd eq => (edges c d cd).mpr ⟨n, ?_⟩⟩
  rw [eq]
  exact h

/-- In any prize witness, every attempted sequence coding must have an edge
indistinguishable from a nonedge at every finite prefix length. The nonedge
may vary with the length, while the edge is fixed. -/
theorem nonedgeAtEveryPrefix (v : X → ℕ → L) (G : SimpleGraph X) (free : G.CliqueFree 4)
    (bad : ¬ Erdos595.IsCountableUnionOfTriangleFree G) :
    ∃ a b, a < b ∧ G.Adj a b ∧ ∀ n : ℕ, ∃ c d, c < d ∧
      pairType (tuplePrefix v n) c d = pairType (tuplePrefix v n) a b ∧ ¬ G.Adj c d := by
  classical
  have h : ¬ HasFiniteCertificates v G := fun cert => bad (countableCover v G free cert)
  unfold HasFiniteCertificates at h
  push Not at h
  exact h

end Erdos595Research.OpenTuple

#print axioms Erdos595Research.OpenTuple.countableCover
#print axioms Erdos595Research.OpenTuple.coverOfPatternUnion
#print axioms Erdos595Research.OpenTuple.nonedgeAtEveryPrefix
