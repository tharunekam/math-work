import ClassifierSym
import ClassifierHallGeometry

/-!
# Hall and radius-four obstructions for cage completion certificates

The original packed checker and symmetry proofs are retained unchanged.
Every additional negative leaf records its root and (for Hall) one failed
subset. Its soundness follows from a pointwise overrelation of every
possible valid completion; no search execution is trusted as a proof.
-/

namespace Cage70.Checker
open Finset Erdos64Cage35
open private rowMask rowMask_lt popLe3 popLe3_eq_min buildCand buildCand_testBit
  actVert distForb distForb_sound setBit2 checkSym applyForbOrbit StateInv
  stateInv_addEdge stateInv_addForb orbit_forbidden checkDeadSide
  checkDeadSide_sound addEdgeList treeEdgesList mkStateInv
  StateInv.adj_sub StateInv.adj_sym StateInv.tree_sub
  StateInv.forb_disj StateInv.forb_sym from ClassifierSym

private theorem marked_degree_lt {n : ℕ} {R : Fin n → Fin n → Bool}
    (rows : ∀ x, (univ.filter (fun z => R x z = true)).card = 3)
    (mat : ℕ)
    (sub : ∀ x z : Fin n, (rowMask n mat x.val).testBit z.val = true → R x z = true)
    (p l : Fin n) (edge : R p l = true)
    (missing : (rowMask n mat p.val).testBit l.val = false) :
    popLe3 (rowMask n mat p.val) < 3 := by
  let marked := univ.filter (fun z : Fin n => (rowMask n mat p.val).testBit z.val = true)
  let actual := univ.filter (fun z : Fin n => R p z = true)
  have hl : l ∈ actual := mem_filter.mpr ⟨mem_univ _, edge⟩
  have bound : marked.card ≤ (actual.erase l).card := by
    apply card_le_card
    intro z hz
    have hz' := (mem_filter.mp hz).2
    apply mem_erase.mpr
    refine ⟨?_, mem_filter.mpr ⟨mem_univ _, sub p z hz'⟩⟩
    intro hzl
    subst z
    rw [missing] at hz'
    cases hz'
  have ac : actual.card = 3 := rows p
  rw [card_erase_of_mem hl, ac] at bound
  rw [popLe3_eq_min (rowMask_lt n mat p.val)]
  change min 3 marked.card < 3
  omega

/-- The marked row plus all still-admissible neighbors when the row is not full. -/
def upperRow (ap al fp p : ℕ) : ℕ :=
  let old := rowMask 35 ap p
  if popLe3 old < 3 then
    old ||| buildCand 35 al (old ||| rowMask 35 fp p ||| distForb 35 ap al p) 20
  else old

def upperRelation (ap al fp : ℕ) (p l : Lab) : Bool :=
  (upperRow ap al fp p.val).testBit l.val

/-- Every actual completion edge occurs in the packed upper relation. -/
theorem upperRelation_contains {R : Lab → Lab → Bool} (h : ValidInc 35 R)
    {ap al fp : ℕ}
    (full : ∀ (p l : Lab), 16 ≤ l.val → l.val < 31 → R p l = true →
      (rowMask 35 ap p.val).testBit l.val = true)
    (sub : ∀ x z : Lab, (rowMask 35 ap x.val).testBit z.val = true → R x z = true)
    (sym : ∀ x z : Lab,
      (rowMask 35 ap x.val).testBit z.val = (rowMask 35 al z.val).testBit x.val)
    (forbidden : ∀ x z : Lab,
      (rowMask 35 fp x.val).testBit z.val = true → R x z = false)
    (p l : Lab) (edge : R p l = true) : upperRelation ap al fp p l = true := by
  cases old : (rowMask 35 ap p.val).testBit l.val with
  | true =>
    dsimp only [upperRelation, upperRow]
    split_ifs <;> simp [Nat.testBit_or, old]
  | false =>
    have degreeP := marked_degree_lt h.rows ap sub p l edge old
    have degreeL := marked_degree_lt h.cols al
      (fun z x hx => sub x z ((sym x z).trans hx)) l p edge
      ((sym p l).symm.trans old)
    have active : l.val < 16 ∨ 31 ≤ l.val := by
      by_contra hn
      have := full p l (by omega) (by omega) edge
      rw [old] at this
      cases this
    have absentF : (rowMask 35 fp p.val).testBit l.val = false := by
      cases hf : (rowMask 35 fp p.val).testBit l.val with
      | false => rfl
      | true => have := forbidden p l hf; rw [edge] at this; cases this
    have absentD : (distForb 35 ap al p.val).testBit l.val = false := by
      cases hd : (distForb 35 ap al p.val).testBit l.val with
      | false => rfl
      | true => exact (distForb_sound h sub sym edge old hd).elim
    have bad : (rowMask 35 ap p.val ||| rowMask 35 fp p.val |||
        distForb 35 ap al p.val).testBit l.val = false := by
      simp only [Nat.testBit_or, old, absentF, absentD, Bool.or_self]
    have candidate : (buildCand 35 al (rowMask 35 ap p.val |||
        rowMask 35 fp p.val ||| distForb 35 ap al p.val) 20).testBit l.val = true := by
      rcases active with hl | hl
      · have a : actVert l.val = l.val := by simp [actVert, hl]
        have hc := buildCand_testBit 35 al
          (rowMask 35 ap p.val ||| rowMask 35 fp p.val ||| distForb 35 ap al p.val)
          20 l.val (by omega) (by simpa only [a] using bad)
          (by simpa only [a] using degreeL)
        simpa only [a] using hc
      · have a : actVert (l.val - 15) = l.val := by
          unfold actVert
          have := l.isLt
          rw [if_neg (by omega)]
          omega
        have hc := buildCand_testBit 35 al
          (rowMask 35 ap p.val ||| rowMask 35 fp p.val ||| distForb 35 ap al p.val)
          20 (l.val - 15) (by have := l.isLt; omega)
          (by simpa only [a] using bad) (by simpa only [a] using degreeL)
        simpa only [a] using hc
    dsimp only [upperRelation, upperRow]
    rw [if_pos degreeP, Nat.testBit_or, old, Bool.false_or]
    exact candidate

def hallLayer (ap : ℕ) (x : Lab) : Finset Lab :=
  univ.filter (fun y => linked (known ap) x y)

/-- The six-bit subset index uses ascending labels in the marked layer. -/
def hallSelection (ap : ℕ) (x : Lab) (choice : ℕ) : Finset Lab :=
  ((((List.finRange 35).filter (fun y => decide (linked (known ap) x y))).zipIdx.filter
    (fun yi => choice.testBit yi.2)).map Prod.fst).toFinset

/-- Materialize candidate rows once before running the finite Hall test. -/
def upperRowTable (ap al fp : ℕ) : Vector ℕ 35 :=
  Vector.ofFn (fun p : Lab => upperRow ap al fp p.val)

def upperRowAt (rows : Vector ℕ 35) (p : Lab) : ℕ := rows[p.val]'p.isLt

private theorem upperRowAt_table (ap al fp : ℕ) (p : Lab) :
    upperRowAt (upperRowTable ap al fp) p = upperRow ap al fp p.val := by
  simp only [upperRowAt, upperRowTable, Vector.getElem_ofFn]

def checkHallSide (ap al fp : ℕ) (x : Lab) (choice : ℕ) : Bool :=
  let rows := upperRowTable ap al fp
  let K := hallLayer ap x
  let T := hallSelection ap x choice
  decide (T ⊆ K ∧
    (T.biUnion (PartialHall.rowFront (upperRowAt rows) x K)).card < 4 * T.card)

theorem checkHallSide_sound {R : Lab → Lab → Bool} (h : ValidInc 35 R)
    {ap al fp : ℕ}
    (full : ∀ (p l : Lab), 16 ≤ l.val → l.val < 31 → R p l = true →
      (rowMask 35 ap p.val).testBit l.val = true)
    (sub : ∀ x z : Lab, (rowMask 35 ap x.val).testBit z.val = true → R x z = true)
    (sym : ∀ x z : Lab,
      (rowMask 35 ap x.val).testBit z.val = (rowMask 35 al z.val).testBit x.val)
    (forbidden : ∀ x z : Lab,
      (rowMask 35 fp x.val).testBit z.val = true → R x z = false)
    (x : Lab) (choice : ℕ) (bad : checkHallSide ap al fp x choice = true) : False := by
  have tested := of_decide_eq_true bad
  have knownLayer : ∀ y ∈ hallLayer ap x, linked R x y := by
    intro y hy
    obtain ⟨hne, l, hx, hy⟩ := (mem_filter.mp hy).2
    exact ⟨hne, l, sub x l hx, sub y l hy⟩
  have contains : ∀ p l, R p l = true →
      (upperRowAt (upperRowTable ap al fp) p).testBit l.val = true := by
    intro p l he
    rw [upperRowAt_table]
    exact upperRelation_contains h full sub sym forbidden p l he
  have bound := PartialHall.partial_hall_rows h
    (upperRowAt (upperRowTable ap al fp)) contains x
    (hallLayer ap x) (hallSelection ap x choice) tested.1 knownLayer
  exact Nat.not_lt_of_ge bound tested.2

def checkRadiusSide (ap al fp : ℕ) (x : Lab) : Bool :=
  let rows := upperRowTable ap al fp
  decide ((PartialHall.rowFourBall (upperRowAt rows) x).card < 31)

theorem checkRadiusSide_sound {R : Lab → Lab → Bool} (h : ValidInc 35 R)
    {ap al fp : ℕ}
    (full : ∀ (p l : Lab), 16 ≤ l.val → l.val < 31 → R p l = true →
      (rowMask 35 ap p.val).testBit l.val = true)
    (sub : ∀ x z : Lab, (rowMask 35 ap x.val).testBit z.val = true → R x z = true)
    (sym : ∀ x z : Lab,
      (rowMask 35 ap x.val).testBit z.val = (rowMask 35 al z.val).testBit x.val)
    (forbidden : ∀ x z : Lab,
      (rowMask 35 fp x.val).testBit z.val = true → R x z = false)
    (x : Lab) (bad : checkRadiusSide ap al fp x = true) : False := by
  have contains : ∀ p l, R p l = true →
      (upperRowAt (upperRowTable ap al fp) p).testBit l.val = true := by
    intro p l he
    rw [upperRowAt_table]
    exact upperRelation_contains h full sub sym forbidden p l he
  have bound := PartialHall.rowFourBall_card h
    (upperRowAt (upperRowTable ap al fp)) contains x
  exact Nat.not_lt_of_ge bound (of_decide_eq_true bad)

inductive HallCert where
  | deadPoint (x : Lab)
  | deadLine (x : Lab)
  | split (p l : Lab) (yes no : HallCert)
  | symSplit (p l : Lab) (s : Fin 9) (yes no : HallCert)
  | model (w : ModelWitness)
  | hallPoint (x : Lab) (choice : ℕ)
  | hallLine (x : Lab) (choice : ℕ)
  | radiusPoint (x : Lab)
  | radiusLine (x : Lab)

def checkHall (b c : Models) : HallCert → ℕ → ℕ → ℕ → ℕ → Bool
  | .hallPoint x choice, ap, al, fp, _ => checkHallSide ap al fp x choice
  | .hallLine x choice, ap, al, _, fl => checkHallSide al ap fl x choice
  | .radiusPoint x, ap, al, fp, _ => checkRadiusSide ap al fp x
  | .radiusLine x, ap, al, _, fl => checkRadiusSide al ap fl x
  | .deadPoint x, ap, al, fp, _ => checkDeadSide 35 ap al fp x.val
  | .deadLine x, ap, al, _, fl => checkDeadSide 35 al ap fl x.val
  | .model w, ap, _, _, _ =>
      decide (CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL)
  | .split p l yes no, ap, al, fp, fl =>
      decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) &&
      checkHall b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      checkHall b c no ap al (setBit2 35 fp p l) (setBit2 35 fl l p)
  | .symSplit p l s yes no, ap, al, fp, fl =>
      let f := applyForbOrbit 35 fp fl p l s
      decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) &&
      checkSym 35 ap al fp fl p l s &&
      checkHall b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      checkHall b c no ap al f.1 f.2

set_option maxHeartbeats 0 in
private theorem checkHall_sound {b c : Models} (cert : HallCert) :
    ∀ {ap al fp fl : ℕ} {R : Lab → Lab → Bool},
      ValidInc 35 R → HasTree 35 R → StateInv 35 R ap al fp fl →
      checkHall b c cert ap al fp fl = true → Supports b c R := by
  induction cert with
  | hallPoint x choice =>
    intro ap al fp fl R hv ht inv ok
    exact (checkHallSide_sound hv
      (fun p l hl1 hl2 hinc => (StateInv.tree_sub inv) p l (internal_line_full (by decide) hv ht hl1 hl2 hinc))
      (StateInv.adj_sub inv) (StateInv.adj_sym inv) (StateInv.forb_disj inv) x choice ok).elim
  | hallLine x choice =>
    intro ap al fp fl R hv ht inv ok
    exact (checkHallSide_sound hv.transpose
      (fun l p hp1 hp2 he => ((StateInv.adj_sym inv) p l).symm.trans
        ((StateInv.tree_sub inv) p l (internal_point_full (by decide) hv ht hp1 hp2 he)))
      (fun z x he => (StateInv.adj_sub inv) x z (((StateInv.adj_sym inv) x z).trans he))
      (fun z x => ((StateInv.adj_sym inv) x z).symm)
      (fun z x he => (StateInv.forb_disj inv) x z (((StateInv.forb_sym inv) x z).trans he)) x choice ok).elim
  | radiusPoint x =>
    intro ap al fp fl R hv ht inv ok
    exact (checkRadiusSide_sound hv
      (fun p l hl1 hl2 hinc => (StateInv.tree_sub inv) p l (internal_line_full (by decide) hv ht hl1 hl2 hinc))
      (StateInv.adj_sub inv) (StateInv.adj_sym inv) (StateInv.forb_disj inv) x ok).elim
  | radiusLine x =>
    intro ap al fp fl R hv ht inv ok
    exact (checkRadiusSide_sound hv.transpose
      (fun l p hp1 hp2 he => ((StateInv.adj_sym inv) p l).symm.trans
        ((StateInv.tree_sub inv) p l (internal_point_full (by decide) hv ht hp1 hp2 he)))
      (fun z x he => (StateInv.adj_sub inv) x z (((StateInv.adj_sym inv) x z).trans he))
      (fun z x => ((StateInv.adj_sym inv) x z).symm)
      (fun z x he => (StateInv.forb_disj inv) x z (((StateInv.forb_sym inv) x z).trans he)) x ok).elim
  | deadPoint x =>
    intro ap al fp fl R hv ht inv ok
    exact (checkDeadSide_sound (by decide) (by decide) hv
      (fun p l hl1 hl2 hinc => (StateInv.tree_sub inv) p l (internal_line_full (by decide) hv ht hl1 hl2 hinc))
      (fun p l1 l2 hp hl1 hl2 hs h1 h2 => half_bound_L (by decide) hv ht hp hl1 hl2 hs h1 h2)
      (StateInv.adj_sub inv) (StateInv.adj_sym inv) (StateInv.forb_disj inv) ok).elim
  | deadLine x =>
    intro ap al fp fl R hv ht inv ok
    exact (checkDeadSide_sound (by decide) (by decide) hv.transpose
      (fun l p hp1 hp2 he => ((StateInv.adj_sym inv) p l).symm.trans
        ((StateInv.tree_sub inv) p l (internal_point_full (by decide) hv ht hp1 hp2 he)))
      (fun l p1 p2 hl hp1 hp2 hs h1 h2 => half_bound_P (by decide) hv ht hl hp1 hp2 hs h1 h2)
      (fun z x he => (StateInv.adj_sub inv) x z (((StateInv.adj_sym inv) x z).trans he))
      (fun z x => ((StateInv.adj_sym inv) x z).symm)
      (fun z x he => (StateInv.forb_disj inv) x z (((StateInv.forb_sym inv) x z).trans he)) ok).elim
  | model w =>
    intro ap al fp fl R hv ht inv ok
    change decide (CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL) = true at ok
    have positive : CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL :=
      of_decide_eq_true ok
    exact supports_mono (S := known ap) (StateInv.adj_sub inv)
      (CageWitness.sound b c (known ap) w.model w.flip w.p w.invP w.l w.invL positive)
  | split p l yes no ihy ihn =>
    intro ap al fp fl R hv ht inv ok
    change (decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) && checkHall b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      checkHall b c no ap al (setBit2 35 fp p l) (setBit2 35 fl l p)) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hp, hl⟩, hy⟩, hn⟩ := ok
    cases edge : R p l with
    | false => exact ihn hv ht (stateInv_addForb p.isLt l.isLt hp hl inv edge) hn
    | true => exact ihy hv ht (stateInv_addEdge p.isLt l.isLt inv edge) hy
  | symSplit p l s yes no ihy ihn =>
    intro ap al fp fl R hv ht inv ok
    by_contra hbad
    change ((decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) && checkSym 35 ap al fp fl p l s) &&
      checkHall b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      checkHall b c no ap al (applyForbOrbit 35 fp fl p l s).1 (applyForbOrbit 35 fp fl p l s).2) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hp, hl⟩, symOK⟩, hy⟩, hn⟩ := ok
    have stable : ∀ (σ τ : Equiv.Perm Lab) (S : Lab → Lab → Bool),
        (¬ Supports b c S) → ¬ Supports b c (fun x z => S (σ x) (τ z)) :=
      fun σ τ S hS hs => hS (supports_of_relabel σ τ hs)
    have orbit := orbit_forbidden (by decide) stable p.isLt l.isLt hp hl
      (by omega : s.val ≤ 8) symOK hv ht inv hbad (by
        intro S hs hst si hno
        cases edge : S p l with
        | false => rfl
        | true => exact (hno (ihy hs hst (stateInv_addEdge p.isLt l.isLt si edge) hy)).elim)
    exact hbad (ihn hv ht orbit hn)

def checkFromHall (b c : Models) (cert : HallCert) (edges absent : List (ℕ × ℕ)) : Bool :=
  let a := addEdgeList 35 (treeEdgesList ++ edges) 0 0
  let f := addEdgeList 35 absent 0 0
  checkHall b c cert a.1 a.2 f.1 f.2

theorem checkFromHall_sound {b c : Models} {cert : HallCert} {R : Lab → Lab → Bool}
    (hv : ValidInc 35 R) (ht : HasTree 35 R) (edges absent : List (ℕ × ℕ))
    (he : ∀ e ∈ edges, ∃ (hp : e.1 < 35) (hl : e.2 < 35), R ⟨e.1,hp⟩ ⟨e.2,hl⟩ = true)
    (hf : ∀ e ∈ absent, ∃ (hp : e.1 < 35) (hl : e.2 < 35),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1,hp⟩ ⟨e.2,hl⟩ = false)
    (ok : checkFromHall b c cert edges absent = true) : Supports b c R :=
  checkHall_sound cert hv ht (mkStateInv (by decide) ht edges absent he hf) ok

end Cage70.Checker
#print axioms Cage70.Checker.checkFromHall_sound
