/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted finite-cardinal Erdős 590 proof in lefttosolve2/open-math-agents,
commit cee0a6c644be72d5a27c43f1c6a17e1dde067a92, Git blob f0e4f908e2321e6538488fcb6c9379f26f25f0ee.
Original proof: open-math-agents contributors; mathematical argument of Milner and Larson.
The proof bodies are unchanged. Imports and the exported theorem are adapted to the w19 helper collection.
-/
import W19ChangPart5

namespace Erdos590Finite
open Cardinal Ordinal Filter Set
open scoped Classical

/- ### Section 6: Canonical `ω ^ ω` Model `W`, Main Theorem, and Universe Lifting -/

structure W where
  len : ℕ
  tuple : NatTuple len

def wLt (x y : W) : Prop :=
  x.len < y.len ∨ ∃ h : x.len = y.len, h ▸ x.tuple < y.tuple

instance : LT W := ⟨wLt⟩
instance : LE W := ⟨fun x y => x = y ∨ wLt x y⟩

lemma wLt_irrefl (x : W) : ¬ (x < x) := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

lemma wLt_trans {x y z : W} (hxy : x < y) (hyz : y < z) : x < z := by
  rcases x with ⟨nx, tx⟩
  rcases y with ⟨ny, ty⟩
  rcases z with ⟨nz, tz⟩
  rcases hxy with h1 | ⟨heq1, h1⟩ <;> rcases hyz with h2 | ⟨heq2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · dsimp only at heq2; subst heq2; exact Or.inl h1
  · dsimp only at heq1; subst heq1; exact Or.inl h2
  · dsimp only at heq1 h1 heq2 h2; subst heq1; subst heq2; exact Or.inr ⟨rfl, lt_trans h1 h2⟩

lemma wLt_trichotomy (x y : W) : x < y ∨ x = y ∨ y < x := by
  rcases x with ⟨nx, tx⟩
  rcases y with ⟨ny, ty⟩
  rcases lt_trichotomy nx ny with hlt | rfl | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy tx ty with hlt | rfl | hgt
    · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hgt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

noncomputable instance : LinearOrder W where
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h1
    · exact hyz
    · rcases hyz with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (wLt_trans h1 h2)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h1
    · rfl
    · rcases hyx with rfl | h2
      · rfl
      · exact (wLt_irrefl x (wLt_trans h1 h2)).elim
  le_total x y := by
    rcases wLt_trichotomy x y with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · exact wLt_irrefl _ h
      · exact wLt_irrefl _ (wLt_trans h h2)
    · rintro ⟨rfl | h, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact h
  toDecidableLE := Classical.decRel _

instance : WellFoundedLT W := by
  constructor
  refine ⟨fun ⟨n, t⟩ => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    induction t using WellFounded.induction (wellFounded_lt (α := NatTuple n)) with
    | h t iht =>
      refine Acc.intro (⟨n, t⟩ : W) fun y hlt => ?_
      rcases y with ⟨m, s⟩
      rcases hlt with hmn | ⟨heq, hst⟩
      · exact ihn m hmn s
      · dsimp only at heq hst; subst heq; exact iht s hst

def toTupleAux : ℕ → ∀ l : List ℕ, NatTuple l.length
  | _, [] => PUnit.unit
  | off, a :: t => toLex (a - off, toTupleAux (a + 1) t)

lemma toListAux_toTupleAux :
    ∀ (l : List ℕ) (off : ℕ), StrictSorted l → (∀ u ∈ l, off ≤ u) →
      toListAux l.length off (toTupleAux off l) = l
  | [], _, _, _ => rfl
  | a :: t, off, hs, hge => by
    have ha : off ≤ a := hge a (by simp)
    have hts : StrictSorted t := (List.pairwise_cons.mp hs).2
    have htge : ∀ u ∈ t, a + 1 ≤ u := fun u hu => by
      have := (List.pairwise_cons.mp hs).1 u hu; omega
    simp only [List.length_cons, toTupleAux, toListAux, ofLex_toLex, Nat.add_sub_of_le ha]
    congr 1
    exact toListAux_toTupleAux t (a + 1) hts htge

lemma list_lex_cons_iff {a b : ℕ} {s t : List ℕ} :
    List.Lex (· < ·) (a :: s) (b :: t) ↔ a < b ∨ (a = b ∧ List.Lex (· < ·) s t) := by
  constructor
  · intro h
    cases h with
    | rel hlt => exact Or.inl hlt
    | cons hrest => exact Or.inr ⟨rfl, hrest⟩
  · rintro (hlt | ⟨rfl, hrest⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons hrest

lemma toListAux_lt_iff (n off : ℕ) (x y : NatTuple n) :
    x < y ↔ List.Lex (· < ·) (toListAux n off x) (toListAux n off y) := by
  induction n generalizing off with
  | zero =>
    constructor
    · intro h; exact (lt_irrefl _ h).elim
    · intro h; cases h
  | succ n ih =>
    rw [Prod.Lex.lt_iff]
    simp only [toListAux, list_lex_cons_iff]
    constructor
    · rintro (hlt | ⟨heq, hlt⟩)
      · exact Or.inl (by omega)
      · refine Or.inr ⟨by omega, ?_⟩
        rw [heq]
        exact (ih (off + (ofLex y).1 + 1) (ofLex x).2 (ofLex y).2).mp hlt
    · rintro (hlt | ⟨heq, hrest⟩)
      · exact Or.inl (by omega)
      · have h1 : (ofLex x).1 = (ofLex y).1 := by omega
        refine Or.inr ⟨h1, (ih (off + (ofLex x).1 + 1) (ofLex x).2 (ofLex y).2).mpr ?_⟩
        simpa [h1] using hrest

def wToList (w : W) : List ℕ := toListAux w.len 0 w.tuple

def listToW (l : List ℕ) : W := ⟨l.length, toTupleAux 0 l⟩

lemma wToList_sorted (w : W) : StrictSorted (wToList w) :=
  toListAux_strictSorted w.len 0 w.tuple

lemma wToList_length (w : W) : (wToList w).length = w.len :=
  toListAux_length w.len 0 w.tuple

lemma wToList_listToW {l : List ℕ} (hl : StrictSorted l) : wToList (listToW l) = l :=
  toListAux_toTupleAux l 0 hl (fun _ _ => Nat.zero_le _)

lemma w_lt_iff_lex (x y : W) :
    x < y ↔ (wToList x).length < (wToList y).length ∨
      ((wToList x).length = (wToList y).length ∧ List.Lex (· < ·) (wToList x) (wToList y)) := by
  rcases x with ⟨nx, tx⟩
  rcases y with ⟨ny, ty⟩
  simp only [wToList_length]
  change (nx < ny ∨ ∃ h : nx = ny, h ▸ tx < ty) ↔ _
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, (toListAux_lt_iff nx 0 tx ty).mp h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, (toListAux_lt_iff nx 0 tx ty).mpr h⟩

lemma listToW_lt_iff {l₁ l₂ : List ℕ} (h₁ : StrictSorted l₁) (h₂ : StrictSorted l₂) :
    listToW l₁ < listToW l₂ ↔ l₁.length < l₂.length ∨ (l₁.length = l₂.length ∧ List.Lex (· < ·) l₁ l₂) := by
  rw [w_lt_iff_lex, wToList_listToW h₁, wToList_listToW h₂]

lemma wToList_injective : Function.Injective wToList := by
  intro x y h
  rcases wLt_trichotomy x y with hlt | rfl | hgt
  · rw [w_lt_iff_lex, h] at hlt
    rcases hlt with h1 | ⟨_, h2⟩
    · exact (lt_irrefl _ h1).elim
    · have : ∀ l : List ℕ, ¬ List.Lex (· < ·) l l := by
        intro l; induction l with
        | nil => intro hl; cases hl
        | cons a t iht => intro hl; cases hl with | rel hr => exact lt_irrefl _ hr | cons hr => exact iht hr
      exact (this _ h2).elim
  · rfl
  · rw [w_lt_iff_lex, h] at hgt
    rcases hgt with h1 | ⟨_, h2⟩
    · exact (lt_irrefl _ h1).elim
    · have : ∀ l : List ℕ, ¬ List.Lex (· < ·) l l := by
        intro l; induction l with
        | nil => intro hl; cases hl
        | cons a t iht => intro hl; cases hl with | rel hr => exact lt_irrefl _ hr | cons hr => exact iht hr
      exact (this _ h2).elim

def padNatTuple : ∀ {k n : ℕ}, k ≤ n → NatTuple k → NatTuple n
  | 0, 0, _, x => x
  | 0, n + 1, _, x => toLex (0, padNatTuple (Nat.zero_le n) x)
  | k + 1, 0, h, _ => absurd h (by omega)
  | k + 1, n + 1, h, x => toLex ((ofLex x).1, padNatTuple (by omega) (ofLex x).2)

lemma padNatTuple_strictMono : ∀ {k n : ℕ} (h : k ≤ n), StrictMono (padNatTuple h)
  | 0, 0, _, _, _, hab => (lt_irrefl _ hab).elim
  | 0, _ + 1, _, _, _, hab => (lt_irrefl _ hab).elim
  | _ + 1, 0, h, _, _, _ => absurd h (by omega)
  | k + 1, n + 1, h, a, b, hab => by
    simp only [padNatTuple]
    rw [Prod.Lex.lt_iff] at hab ⊢
    rcases hab with hlt | ⟨heq, hlt⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, padNatTuple_strictMono (by omega) hlt⟩

lemma omega_opow_omega_eq_iSup.{u} :
    ((ω : Ordinal.{u}) ^ (ω : Ordinal.{u})) = ⨆ n : ℕ, (ω : Ordinal.{u}) ^ n := by
  apply le_antisymm
  · rw [(Ordinal.isNormal_opow (a := (ω : Ordinal.{u})) Ordinal.one_lt_omega0).le_iff_forall_le
      Ordinal.isSuccLimit_omega0]
    intro a ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
    rw [Ordinal.opow_natCast]
    exact le_ciSup Ordinal.bddAbove_of_small n
  · refine ciSup_le fun n => ?_
    rw [← Ordinal.opow_natCast]
    exact le_of_lt ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
      (Ordinal.natCast_lt_omega0 n))

lemma lift_omega_pow_nat.{u} (n : ℕ) :
    Ordinal.lift.{u, 0} ((ω : Ordinal.{0}) ^ n) = (ω : Ordinal.{u}) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Ordinal.lift_mul, ih, Ordinal.lift_omega0]

lemma lift_omega_opow_omega.{u} :
    Ordinal.lift.{u, 0} ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) =
      (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) := by
  apply le_antisymm
  · rw [omega_opow_omega_eq_iSup.{u}]
    by_contra hgt
    have hlt : (⨆ n : ℕ, (ω : Ordinal.{u}) ^ n) <
        Ordinal.lift.{u, 0} ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) := not_le.mp hgt
    obtain ⟨y, hy_lt, hy_eq⟩ := Ordinal.lt_lift_iff.mp hlt
    rw [omega_opow_omega_eq_iSup.{0}] at hy_lt
    have hex : ∃ n : ℕ, y < (ω : Ordinal.{0}) ^ n := by
      by_contra hall
      push Not at hall
      have hle : (⨆ n : ℕ, (ω : Ordinal.{0}) ^ n) ≤ y := ciSup_le hall
      exact not_lt_of_ge hle hy_lt
    obtain ⟨n, hn⟩ := hex
    have hlt_u : Ordinal.lift.{u, 0} y < (ω : Ordinal.{u}) ^ n := by
      rw [← lift_omega_pow_nat.{u} n]
      exact Ordinal.lift_lt.mpr hn
    rw [hy_eq] at hlt_u
    exact not_lt_of_ge (le_ciSup Ordinal.bddAbove_of_small n) hlt_u
  · rw [omega_opow_omega_eq_iSup.{u}]
    refine ciSup_le fun n => ?_
    rw [← lift_omega_pow_nat.{u} n, Ordinal.lift_le, omega_opow_omega_eq_iSup.{0}]
    exact le_ciSup Ordinal.bddAbove_of_small n

lemma typeLT_W : typeLT W = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) := by
  apply le_antisymm
  · by_contra hgt
    have hlt : (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) < typeLT W := not_le.mp hgt
    let x : W := Ordinal.enum ((· < ·) : W → W → Prop) ⟨(ω : Ordinal.{0}) ^ (ω : Ordinal.{0}), hlt⟩
    have htypein : Ordinal.typein ((· < ·) : W → W → Prop) x = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) :=
      Ordinal.typein_enum _ _
    have hseg_eq : typeLT ({ y : W | y < x } : Set W) = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) := by
      rw [← htypein]
      rfl
    let emb : ({ y : W | y < x } : Set W) → (Fin (x.len + 1) ×ₗ NatTuple x.len) := fun y =>
      have hy : y.1.len ≤ x.len := by
        rcases y.2 with h1 | ⟨h1, _⟩ <;> omega
      toLex (⟨y.1.len, by omega⟩, padNatTuple hy y.1.tuple)
    have hemb : StrictMono emb := by
      intro y₁ y₂ hy
      dsimp only [emb]
      rw [Prod.Lex.lt_iff]
      rcases hy with h1 | ⟨h1, h2⟩
      · exact Or.inl (Fin.mk_lt_mk.mpr h1)
      · refine Or.inr ⟨Fin.ext h1, ?_⟩
        cases y₁ with | mk y₁ hy₁ =>
        cases y₂ with | mk y₂ hy₂ =>
        cases y₁ with | mk n₁ t₁ =>
        cases y₂ with | mk n₂ t₂ =>
        dsimp only at h1 h2 ⊢
        subst h1
        exact padNatTuple_strictMono _ h2
    have hle : (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) ≤
        (ω : Ordinal.{0}) ^ x.len * ((x.len + 1 : ℕ) : Ordinal.{0}) := by
      rw [← hseg_eq]
      calc typeLT ({ y : W | y < x } : Set W)
          ≤ typeLT (Fin (x.len + 1) ×ₗ NatTuple x.len) := typeLT_le_of_strictMono emb hemb
        _ = (typeLT (NatTuple x.len)) * (typeLT (Fin (x.len + 1))) := typeLT_prodLex
        _ = (ω : Ordinal.{0}) ^ x.len * ((x.len + 1 : ℕ) : Ordinal.{0}) := by
            rw [typeLT_natTuple, Ordinal.type_fin]
    have hlt2 : (ω : Ordinal.{0}) ^ x.len * ((x.len + 1 : ℕ) : Ordinal.{0}) <
        (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) := by
      have hpos : (0 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ x.len := by
        rw [← Ordinal.opow_natCast]
        exact Ordinal.opow_pos _ Ordinal.omega0_pos
      calc (ω : Ordinal.{0}) ^ x.len * ((x.len + 1 : ℕ) : Ordinal.{0})
          < (ω : Ordinal.{0}) ^ x.len * ω :=
            mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 _) hpos
        _ = (ω : Ordinal.{0}) ^ (x.len + 1) := (pow_succ ω x.len).symm
        _ = (ω : Ordinal.{0}) ^ ((x.len + 1 : ℕ) : Ordinal.{0}) := (Ordinal.opow_natCast ω _).symm
        _ < (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) :=
            (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Ordinal.natCast_lt_omega0 _)
    exact not_lt_of_ge hle hlt2
  · rw [omega_opow_omega_eq_iSup]
    refine ciSup_le fun n => ?_
    rw [← typeLT_natTuple n]
    exact typeLT_le_of_strictMono (fun t => ⟨n, t⟩) (fun _ _ h => Or.inr ⟨rfl, h⟩)

lemma ramsey_W (m : ℕ) (R B : SimpleGraph W) (hcomp : IsCompl R B) :
    (∃ s : Set W, R.IsClique s ∧ typeLT s = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) ∨
    (∃ s : Finset W, B.IsClique (s : Set W) ∧ s.card = m) := by
  by_cases hm0 : m = 0
  · subst hm0; right; exact ⟨∅, by simp, by simp⟩
  by_cases hm1 : m = 1
  · subst hm1; right; exact ⟨{⟨0, PUnit.unit⟩}, by simp [SimpleGraph.IsClique], by simp⟩
  have hm2 : 2 ≤ m := by omega
  by_contra hno
  push Not at hno
  obtain ⟨hnoR, hnoB⟩ := hno
  -- Step 1: For each `n ≥ 0`, embed `NatTuple n` strictly monotonically into level `n * m` as a red clique
  have hlevel : ∀ n : ℕ, ∃ ψ : NatTuple n → W,
      StrictMono ψ ∧ (∀ t, (ψ t).len = n * m) ∧ R.IsClique (Set.range ψ) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun _ => ⟨0, PUnit.unit⟩, fun _ _ h => (lt_irrefl _ h).elim, fun _ => by simp, ?_⟩
      rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne; exact (hne rfl).elim
    have hn1 : 1 ≤ n := by omega
    have hE_le : (n - 1) * (m - 1) + 1 ≤ n * m := by
      calc (n - 1) * (m - 1) + 1
          ≤ (n - 1) * m + m := by
            have := Nat.mul_le_mul_left (n - 1) (show m - 1 ≤ m by omega)
            omega
        _ = n * m := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn1]
    let emb : NatTuple ((n - 1) * (m - 1) + 1) → W :=
      fun t => ⟨n * m, padNatTuple hE_le t⟩
    have hemb : StrictMono emb := fun _ _ h => Or.inr ⟨rfl, padNatTuple_strictMono hE_le h⟩
    let Rn : SimpleGraph (NatTuple ((n - 1) * (m - 1) + 1)) := R.comap emb
    let Bn : SimpleGraph (NatTuple ((n - 1) * (m - 1) + 1)) := B.comap emb
    have hcomp_n : IsCompl Rn Bn := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff]; ext a b
        simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, Rn, Bn,
          SimpleGraph.comap_adj]
        intro hr hb
        have hbot : (R ⊓ B).Adj (emb a) (emb b) := ⟨hr, hb⟩
        rw [hcomp.disjoint.eq_bot] at hbot; exact hbot
      · rw [codisjoint_iff]; ext a b
        simp only [SimpleGraph.sup_adj, SimpleGraph.top_adj, Rn, Bn, SimpleGraph.comap_adj]
        constructor
        · rintro (hr | hb)
          · exact fun h => R.loopless.irrefl _ (h ▸ hr)
          · exact fun h => B.loopless.irrefl _ (h ▸ hb)
        · intro hne
          have htop : (R ⊔ B).Adj (emb a) (emb b) := by
            rw [hcomp.codisjoint.eq_top]; exact hemb.injective.ne hne
          exact htop
    rcases ramsey_natTuple n hn1 m (by omega) Rn Bn hcomp_n with ⟨s, hsR, hstype⟩ | ⟨s, hsB, hscard⟩
    · have hiso : Nonempty (((· < ·) : NatTuple n → _ → Prop) ≃r ((· < ·) : s → _ → Prop)) :=
        Ordinal.type_eq.mp (by rw [typeLT_natTuple, hstype])
      obtain ⟨iso⟩ := hiso
      refine ⟨fun t => emb (iso t).1,
        fun a b hab => hemb (iso.map_rel_iff.mpr hab),
        fun _ => rfl, ?_⟩
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
      exact hsR (iso a).2 (iso b).2 (fun h => hne (by simp [h]))
    · exfalso
      refine hnoB (s.image emb) ?_ (by rw [Finset.card_image_of_injective s hemb.injective, hscard])
      intro u hu v hv huv
      simp only [Finset.coe_image, Set.mem_image] at hu hv
      rcases hu with ⟨a, ha, rfl⟩; rcases hv with ⟨b, hb, rfl⟩
      exact hsB ha hb (fun h => huv (congrArg emb h))
  let ψ : ∀ n, NatTuple n → W := fun n => Classical.choose (hlevel n)
  have hψ : ∀ n, StrictMono (ψ n) ∧ (∀ t, (ψ n t).len = n * m) ∧ R.IsClique (Set.range (ψ n)) :=
    fun n => Classical.choose_spec (hlevel n)
  let Ψ : W → W := fun w => ψ w.len w.tuple
  have hΨ_mono : StrictMono Ψ := by
    rintro ⟨n₁, t₁⟩ ⟨n₂, t₂⟩ hlt
    rcases hlt with h1 | ⟨heq, h1⟩
    · left
      rw [(hψ n₁).2.1, (hψ n₂).2.1]
      exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
    · dsimp only at heq h1
      subst heq
      exact (hψ n₁).1 h1
  let R' : SimpleGraph W := R.comap Ψ
  let B' : SimpleGraph W := B.comap Ψ
  have hcomp' : IsCompl R' B' := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]; ext a b
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, R', B',
        SimpleGraph.comap_adj]
      intro hr hb
      have hbot : (R ⊓ B).Adj (Ψ a) (Ψ b) := ⟨hr, hb⟩
      rw [hcomp.disjoint.eq_bot] at hbot; exact hbot
    · rw [codisjoint_iff]; ext a b
      simp only [SimpleGraph.sup_adj, SimpleGraph.top_adj, R', B', SimpleGraph.comap_adj]
      constructor
      · rintro (hr | hb)
        · exact fun h => R.loopless.irrefl _ (h ▸ hr)
        · exact fun h => B.loopless.irrefl _ (h ▸ hb)
      · intro hne
        have htop : (R ⊔ B).Adj (Ψ a) (Ψ b) := by
          rw [hcomp.codisjoint.eq_top]; exact hΨ_mono.injective.ne hne
        exact htop
  have hsame_len_red : ∀ x y : W, x.len = y.len → x ≠ y → R'.Adj x y := by
    rintro ⟨nx, tx⟩ ⟨ny, ty⟩ hlen hne
    dsimp only at hlen; subst hlen
    exact (hψ nx).2.2 ⟨tx, rfl⟩ ⟨ty, rfl⟩ (fun h => hne (hΨ_mono.injective h))
  -- Step 2: Apply Lemma 3.6 to `B'` on strictly sorted lists
  let g : List ℕ → List ℕ → Bool := fun x y => decide (B'.Adj (listToW x) (listToW y))
  obtain ⟨e, j, he, he0, hj_spec⟩ := larson_lemma_3_6 g
  -- Step 3: Rule out `j l = true` for every `l ≥ 1` via Lemma 3.7
  have hj_false : ∀ l ≥ 1, j l = false := by
    intro l hl
    by_contra hne
    have hj_true : j l = true := by cases h : j l <;> simp_all
    let e' : ℕ → ℕ := fun t => e (l + 1 + t)
    have he' : StrictMono e' := fun a b hab => he (by omega)
    have he'0 : 1 ≤ e' 0 := le_trans he0 (he.monotone (Nat.zero_le _))
    obtain ⟨x, hx_sort, hx_fb⟩ := larson_lemma_3_7 he' he'0 m l (by omega) hl
    let M : Finset W := Finset.univ.image (fun i : Fin m => Ψ (listToW (x i)))
    have hx_inj : Function.Injective (fun i : Fin m => listToW (x i)) := by
      intro i₁ i₂ heq
      by_contra hne_i
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · obtain ⟨zs, ⟨_, _, _, _, hlen_lt, _, _, _, _, _, _, _, _⟩, _⟩ := hx_fb i₁ i₂ hlt
        have := congrArg W.len heq
        simp only [listToW] at this; omega
      · obtain ⟨zs, ⟨_, _, _, _, hlen_lt, _, _, _, _, _, _, _, _⟩, _⟩ := hx_fb i₂ i₁ hgt
        have := congrArg W.len heq
        simp only [listToW] at this; omega
    have hM_card : M.card = m := by
      change (Finset.univ.image (Ψ ∘ fun i : Fin m => listToW (x i))).card = m
      rw [Finset.card_image_of_injective _ (hΨ_mono.injective.comp hx_inj), Finset.card_univ,
        Fintype.card_fin]
    refine hnoB M ?_ hM_card
    intro u hu v hv huv
    simp only [M, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    rcases hu with ⟨i₁, rfl⟩; rcases hv with ⟨i₂, rfl⟩
    have hi_ne : i₁ ≠ i₂ := fun h => huv (by simp [h])
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · obtain ⟨zs, hfb, hzs_in⟩ := hx_fb i₁ i₂ hlt
      have hzs_gt : ∀ u ∈ zs, e l < u ∧ u ∈ Set.range e := by
        intro u hu
        rcases hzs_in u hu with ⟨t, rfl⟩
        exact ⟨he (by omega), ⟨l + 1 + t, rfl⟩⟩
      have hcol := hj_spec l hl (x i₁) (x i₂) zs hfb hzs_gt
      rw [hj_true] at hcol
      exact of_decide_eq_true hcol
    · obtain ⟨zs, hfb, hzs_in⟩ := hx_fb i₂ i₁ hgt
      have hzs_gt : ∀ u ∈ zs, e l < u ∧ u ∈ Set.range e := by
        intro u hu
        rcases hzs_in u hu with ⟨t, rfl⟩
        exact ⟨he (by omega), ⟨l + 1 + t, rfl⟩⟩
      have hcol := hj_spec l hl (x i₂) (x i₁) zs hfb hzs_gt
      rw [hj_true] at hcol
      exact (of_decide_eq_true hcol).symm
  -- Step 4: Apply Lemma 3.8 to obtain a red `ω ^ ω` in `R'`, hence in `R`
  obtain ⟨X, hX_sort, hX_emb, hX_fb⟩ := larson_lemma_3_8 he he0
  let S : Set W := listToW '' X
  have hS_red : R'.IsClique S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rcases lt_trichotomy x.length y.length with hlt | heq | hgt
    · obtain ⟨l, hl, zs, hfb, hzs⟩ := hX_fb x hx y hy hlt
      have hcol := hj_spec l hl x y zs hfb hzs
      rw [hj_false l hl] at hcol
      have hnotB : ¬ B'.Adj (listToW x) (listToW y) := of_decide_eq_false hcol
      have htop : (R' ⊔ B').Adj (listToW x) (listToW y) := by
        rw [hcomp'.codisjoint.eq_top]; exact hne
      exact htop.resolve_right hnotB
    · exact hsame_len_red _ _ heq hne
    · obtain ⟨l, hl, zs, hfb, hzs⟩ := hX_fb y hy x hx hgt
      have hcol := hj_spec l hl y x zs hfb hzs
      rw [hj_false l hl] at hcol
      have hnotB : ¬ B'.Adj (listToW y) (listToW x) := of_decide_eq_false hcol
      have htop : (R' ⊔ B').Adj (listToW y) (listToW x) := by
        rw [hcomp'.codisjoint.eq_top]; exact hne.symm
      exact (htop.resolve_right hnotB).symm
  have hS_type : typeLT S = (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) := by
    apply le_antisymm
    · rw [← typeLT_W]
      exact typeLT_le_of_strictMono Subtype.val (fun _ _ h => h)
    · rw [omega_opow_omega_eq_iSup]
      refine ciSup_le fun j => ?_
      by_cases hj0 : j = 0
      · subst hj0
        obtain ⟨f, hfX, _, _⟩ := hX_emb 1 (le_refl 1)
        have hne : S.Nonempty := ⟨listToW (f (toLex (0, PUnit.unit))), f _, hfX _, rfl⟩
        obtain ⟨s0, hs0⟩ := hne
        have h1 : typeLT PUnit ≤ typeLT S :=
          typeLT_le_of_strictMono (fun _ => ⟨s0, hs0⟩) (fun _ _ h => (lt_irrefl _ h).elim)
        simpa [Ordinal.type_eq_one_of_unique] using h1
      · obtain ⟨f, hfX, hflen, hflex⟩ := hX_emb j (by omega)
        rw [← typeLT_natTuple j]
        refine typeLT_le_of_strictMono (fun a => ⟨listToW (f a), f a, hfX a, rfl⟩) ?_
        intro a b hab
        change listToW (f a) < listToW (f b)
        rw [listToW_lt_iff (hX_sort _ (hfX a)) (hX_sort _ (hfX b))]
        exact Or.inr ⟨hflen a b, hflex a b hab⟩
  refine hnoR (Ψ '' S) ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hS_red ha hb (fun h => hne (congrArg Ψ h))
  · let iso : ((· < ·) : S → S → Prop) ≃r ((· < ·) : (Ψ '' S) → (Ψ '' S) → Prop) :=
      { toEquiv := Equiv.ofBijective (fun a => ⟨Ψ a.1, a.1, a.2, rfl⟩)
          ⟨fun a b h => Subtype.ext (hΨ_mono.injective (by simpa using congrArg Subtype.val h)),
           fun ⟨_, a, ha, hfa⟩ => ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
        map_rel_iff' := by intro _ _; exact hΨ_mono.lt_iff_lt }
    exact iso.symm.ordinalType_congr.trans hS_type

lemma milner_larson_ordinal.{u} (m : ℕ) :
    OrdinalCardinalRamsey.{u} (ω ^ ω) (ω ^ ω) m := by
  intro red blue hcomp
  have htype : typeLT (ULift.{u, 0} W) = (ω : Ordinal.{u}) ^ (ω : Ordinal.{u}) := by
    rw [Ordinal.type_lt_ulift, typeLT_W, lift_omega_opow_omega.{u}]
  have he_ex : Nonempty (((· < ·) : ULift.{u, 0} W → _ → Prop) ≃r
      ((· < ·) : ((ω : Ordinal.{u}) ^ (ω : Ordinal.{u})).ToType → _ → Prop)) :=
    Ordinal.type_eq.mp (htype.trans (Ordinal.type_toType _).symm)
  obtain ⟨e⟩ := he_ex
  let emb : W → ((ω : Ordinal.{u}) ^ (ω : Ordinal.{u})).ToType := fun w => e (ULift.up w)
  have hemb_mono : StrictMono emb := fun _ _ h => e.map_rel_iff.mpr h
  let R : SimpleGraph W := red.comap emb
  let B : SimpleGraph W := blue.comap emb
  have hRB_comp : IsCompl R B := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]; ext p q
      simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, R, B,
        SimpleGraph.comap_adj]
      intro hr hb
      have hbot : (red ⊓ blue).Adj (emb p) (emb q) := ⟨hr, hb⟩
      rw [hcomp.disjoint.eq_bot] at hbot; exact hbot
    · rw [codisjoint_iff]; ext p q
      simp only [SimpleGraph.sup_adj, SimpleGraph.top_adj, R, B, SimpleGraph.comap_adj]
      constructor
      · rintro (hr | hb)
        · exact fun h => red.loopless.irrefl _ (h ▸ hr)
        · exact fun h => blue.loopless.irrefl _ (h ▸ hb)
      · intro hne
        have htop : (red ⊔ blue).Adj (emb p) (emb q) := by
          rw [hcomp.codisjoint.eq_top]; exact hemb_mono.injective.ne hne
        exact htop
  rcases ramsey_W m R B hRB_comp with ⟨s, hsR, hstype⟩ | ⟨s, hsB, hscard⟩
  · left
    refine ⟨emb '' s, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact hsR ha hb (fun h => hne (congrArg emb h))
    · let iso : ((· < ·) : ULift.{u, 0} s → _ → Prop) ≃r
          ((· < ·) : (emb '' s) → _ → Prop) :=
        { toEquiv := Equiv.ofBijective (fun a => ⟨emb a.down.1, a.down.1, a.down.2, rfl⟩)
            ⟨fun a b h => ULift.ext _ _ (Subtype.ext
                (hemb_mono.injective (by simpa using congrArg Subtype.val h))),
             fun ⟨_, a, ha, hfa⟩ => ⟨ULift.up ⟨a, ha⟩, Subtype.ext hfa⟩⟩
          map_rel_iff' := by intro _ _; exact hemb_mono.lt_iff_lt }
      rw [iso.symm.ordinalType_congr, Ordinal.type_lt_ulift, hstype, lift_omega_opow_omega.{u}]
  · right
    refine ⟨(s.image emb : Set _), ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_image, Set.mem_image] at hu hv
      rcases hu with ⟨a, ha, rfl⟩; rcases hv with ⟨b, hb, rfl⟩
      exact hsB ha hb (fun h => huv (congrArg emb h))
    · simp only [Finset.coe_sort_coe, Cardinal.mk_coe_finset,
        Finset.card_image_of_injective s hemb_mono.injective, hscard]

end Erdos590Finite
