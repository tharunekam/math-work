import W390SplitLink
import Mathlib.Tactic

namespace W390LinkVC

variable {V : Type*}

/-- Vertices in the order of the two disjoint edges. -/
def MatchingAt (A : V → V → Bool) (a b c d : V) : Prop :=
  A a b = true ∧ A c d = true ∧ A a c = false ∧ A a d = false ∧
    A b c = false ∧ A b d = false

/-- Clique a,b,c,d with two nonadjacent vertices adjacent to ab and cd respectively. -/
def SplitAt (A : V → V → Bool) (a b c d x y : V) : Prop :=
  A a b = true ∧ A a c = true ∧ A a d = true ∧ A b c = true ∧ A b d = true ∧
    A c d = true ∧ A x y = false ∧ A x a = true ∧ A x b = true ∧ A x c = false ∧
    A x d = false ∧ A y a = false ∧ A y b = false ∧ A y c = true ∧ A y d = true

def AvoidsMatching (A : V → V → Bool) : Prop := ∀ a b c d, ¬ MatchingAt A a b c d

def AvoidsSplit (A : V → V → Bool) : Prop := ∀ a b c d x y, ¬ SplitAt A a b c d x y

def HomSix (A : V → V → Bool) (s : Fin 6 → V) (bit : Bool) : Prop :=
  ∀ i j, i < j → A (s i) (s j) = bit

/-- Only the two-element traces are needed from a shattered six-set. -/
def HasPairTraces (A : V → V → Bool) (s : Fin 6 → V) : Prop :=
  ∀ i j : Fin 6, i < j → ∃ x, ∀ k : Fin 6, A x (s k) = decide (k = i ∨ k = j)

private theorem adjacent_of_incomparable {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) {x y a b : V}
    (hxa : A x a = true) (hyb : A y b = true) (hxb : A x b = false)
    (hya : A y a = false) (hab : A a b = false) : A x y = true := by
  cases hxy : A x y with
  | true => rfl
  | false => exact (hm x a y b ⟨hxa, hyb, hxy, hxb, (symm a y).trans hya, hab⟩).elim

/-- A clique or independent set on six vertices cannot have all two-element
neighborhood traces in a graph avoiding the two specified induced patterns. -/
theorem homogeneous_six_forbids_traces {A : V → V → Bool} (symm : ∀ x y, A x y = A y x)
    (hm : AvoidsMatching A) (hs : AvoidsSplit A) (s : Fin 6 → V) (bit : Bool)
    (hhom : HomSix A s bit) (htrace : HasPairTraces A s) : False := by
  cases bit with
  | true =>
    obtain ⟨x, hx⟩ := htrace 0 1 (by decide)
    obtain ⟨y, hy⟩ := htrace 2 3 (by decide)
    cases hxy : A x y with
    | true => exact hm x y (s 4) (s 5) ⟨hxy, hhom 4 5 (by decide), hx 4, hx 5, hy 4, hy 5⟩
    | false =>
      exact hs (s 0) (s 1) (s 2) (s 3) x y
        ⟨hhom 0 1 (by decide), hhom 0 2 (by decide), hhom 0 3 (by decide),
         hhom 1 2 (by decide), hhom 1 3 (by decide), hhom 2 3 (by decide), hxy,
         hx 0, hx 1, hx 2, hx 3, hy 0, hy 1, hy 2, hy 3⟩
  | false =>
    obtain ⟨r0, h0⟩ := htrace 0 2 (by decide)
    obtain ⟨r1, h1⟩ := htrace 0 3 (by decide)
    obtain ⟨r2, h2⟩ := htrace 1 4 (by decide)
    obtain ⟨r3, h3⟩ := htrace 1 5 (by decide)
    have e01 : A r0 r1 = true :=
      adjacent_of_incomparable symm hm (h0 2) (h1 3) (h0 3) (h1 2)
        (hhom 2 3 (by decide))
    have e02 : A r0 r2 = true :=
      adjacent_of_incomparable symm hm (h0 2) (h2 4) (h0 4) (h2 2)
        (hhom 2 4 (by decide))
    have e03 : A r0 r3 = true :=
      adjacent_of_incomparable symm hm (h0 2) (h3 5) (h0 5) (h3 2)
        (hhom 2 5 (by decide))
    have e12 : A r1 r2 = true :=
      adjacent_of_incomparable symm hm (h1 3) (h2 4) (h1 4) (h2 3)
        (hhom 3 4 (by decide))
    have e13 : A r1 r3 = true :=
      adjacent_of_incomparable symm hm (h1 3) (h3 5) (h1 5) (h3 3)
        (hhom 3 5 (by decide))
    have e23 : A r2 r3 = true :=
      adjacent_of_incomparable symm hm (h2 4) (h3 5) (h2 5) (h3 4)
        (hhom 4 5 (by decide))
    exact hs r0 r1 r2 r3 (s 0) (s 1)
      ⟨e01, e02, e03, e12, e13, e23, hhom 0 1 (by decide),
       (symm (s 0) r0).trans (h0 0), (symm (s 0) r1).trans (h1 0), (symm (s 0) r2).trans (h2 0), (symm (s 0) r3).trans (h3 0),
       (symm (s 1) r0).trans (h0 1), (symm (s 1) r1).trans (h1 1), (symm (s 1) r2).trans (h2 1), (symm (s 1) r3).trans (h3 1)⟩

section Ramsey

variable [DecidableEq V]

def HomSet (A : V → V → Bool) (S : Finset V) (bit : Bool) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A x y = bit

def HasHomSet (A : V → V → Bool) (S : Finset V) (k : ℕ) (bit : Bool) : Prop :=
  ∃ T ⊆ S, T.card = k ∧ HomSet A T bit

omit [DecidableEq V] in
private theorem singleton_hom (A : V → V → Bool) {S : Finset V} (hn : 0 < S.card)
    (bit : Bool) : HasHomSet A S 1 bit := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hn
  refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton _, ?_⟩
  intro x hx y hy hne
  exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim

omit [DecidableEq V] in
private theorem hom_mono {A : V → V → Bool} {S T : Finset V} (h : T ⊆ S)
    {k : ℕ} {bit : Bool} (hT : HasHomSet A T k bit) : HasHomSet A S k bit := by
  obtain ⟨U, hU, hc, hmono⟩ := hT
  exact ⟨U, fun x hx => h (hU hx), hc, hmono⟩

private theorem extend_hom {A : V → V → Bool} (symm : ∀ x y, A x y = A y x)
    {S T : Finset V} {v : V} (hv : v ∈ S) (hT : T ⊆ S.erase v)
    {bit : Bool} (hcol : ∀ x ∈ T, A v x = bit) {k : ℕ}
    (h : HasHomSet A T k bit) : HasHomSet A S (k+1) bit := by
  obtain ⟨U, hU, hc, hmono⟩ := h
  have hnot : v ∉ U := fun h => Finset.notMem_erase v S (hT (hU h))
  refine ⟨insert v U, Finset.insert_subset hv (fun x hx => (Finset.mem_erase.mp (hT (hU hx))).2),
    (Finset.card_insert_of_notMem hnot).trans (by rw [hc]), ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with hxv | hxU
  · subst x
    rcases Finset.mem_insert.mp hy with hyv | hyU
    · exact (hxy hyv.symm).elim
    · exact hcol y (hU hyU)
  · rcases Finset.mem_insert.mp hy with hyv | hyU
    · subst y
      exact (symm x v).trans (hcol x (hU hxU))
    · exact hmono x hxU y hyU hxy

/-- The Pascal recursion gives the usual binomial upper bound on two-color Ramsey numbers. -/
theorem ramsey_binomial (A : V → V → Bool) (symm : ∀ x y, A x y = A y x) (r b : ℕ) :
    ∀ S : Finset V, (r+b).choose r ≤ S.card →
      HasHomSet A S (r+1) true ∨ HasHomSet A S (b+1) false := by
  classical
  induction r generalizing b with
  | zero =>
    intro S hS
    exact Or.inl (singleton_hom A (by simpa using hS) true)
  | succ r ihr =>
    induction b with
    | zero =>
      intro S hS
      exact Or.inr (singleton_hom A (by simpa using hS) false)
    | succ b ihb =>
      intro S hS
      let K := r+b+1
      have hp : 0 < (r+1+(b+1)).choose (r+1) := Nat.choose_pos (by omega)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le hp hS)
      let X := S.erase v
      let R := X.filter (fun w => A v w = true)
      let B := X \ R
      have hrx : R ⊆ X := Finset.filter_subset _ _
      have hbx : B ⊆ X := Finset.sdiff_subset
      have hx : X.card = S.card - 1 := Finset.card_erase_of_mem hv
      have hparts : B.card + R.card = X.card := Finset.card_sdiff_add_card_eq_card hrx
      have hrec : (r+1+(b+1)).choose (r+1) = K.choose r + K.choose (r+1) := by
        rw [show r+1+(b+1) = K+1 by dsimp [K]; omega, Nat.choose_succ_succ]
      have hblue (x : V) (h : x ∈ B) : A v x = false := by
        have hn : x ∉ R := (Finset.mem_sdiff.mp h).2
        have hnx : x ∈ X := hbx h
        cases he : A v x with
        | false => rfl
        | true => exact (hn (Finset.mem_filter.mpr ⟨hnx, he⟩)).elim
      by_cases hlarge : K.choose r ≤ R.card
      · have hr : (r+(b+1)).choose r ≤ R.card := by
          simpa only [show r + (b+1) = K by dsimp [K]; omega] using hlarge
        rcases ihr (b+1) R hr with h | h
        · exact Or.inl (extend_hom symm hv hrx (fun _ hx => (Finset.mem_filter.mp hx).2) h)
        · exact Or.inr (hom_mono (fun _ hx => (Finset.mem_erase.mp (hrx hx)).2) h)
      · have hb : (r+1+b).choose (r+1) ≤ B.card := by
          rw [show r+1+b = K by dsimp [K]; omega]
          omega
        rcases ihb B hb with h | h
        · exact Or.inl (hom_mono (fun _ hx => (Finset.mem_erase.mp (hbx hx)).2) h)
        · exact Or.inr (extend_hom symm hv hbx hblue h)

/-- All neighborhood traces on the column set are realized by rows of the ambient graph. -/
def Shattered (A : V → V → Bool) (S : Finset V) : Prop :=
  ∀ T : Finset V, T ⊆ S → ∃ w : V, ∀ v ∈ S, A w v = decide (v ∈ T)

private theorem no_shattered_hom {A : V → V → Bool} (symm : ∀ x y, A x y = A y x)
    (hm : AvoidsMatching A) (hs : AvoidsSplit A) {S : Finset V} (hS : Shattered A S)
    (bit : Bool) (hh : HasHomSet A S 6 bit) : False := by
  classical
  obtain ⟨T, hT, hc, hhom⟩ := hh
  let e : T ≃ Fin 6 := Fintype.equivFinOfCardEq (by simpa using hc)
  let s (i : Fin 6) : V := (e.symm i).val
  have hi : Function.Injective s := Subtype.val_injective.comp e.symm.injective
  have ht (i : Fin 6) : s i ∈ T := (e.symm i).property
  have hhom6 : HomSix A s bit := fun i j hij =>
    hhom _ (ht i) _ (ht j) (fun h => hij.ne (hi h))
  apply homogeneous_six_forbids_traces symm hm hs s bit hhom6
  intro i j _
  have hsub : ({s i, s j} : Finset V) ⊆ S :=
    Finset.insert_subset (hT (ht i)) (Finset.singleton_subset_iff.mpr (hT (ht j)))
  obtain ⟨w, hw⟩ := hS {s i, s j} hsub
  refine ⟨w, fun k => ?_⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton, hi.eq_iff] using hw (s k) (hT (ht k))

/-- A symmetric graph avoiding a matching and the specified split graph has
no shattered neighborhood trace on 252 vertices. -/
theorem vc_bound {A : V → V → Bool} (symm : ∀ x y, A x y = A y x)
    (hm : AvoidsMatching A) (hs : AvoidsSplit A) {S : Finset V}
    (hc : 252 ≤ S.card) : ¬ Shattered A S := by
  intro hS
  have hsize : (5+5).choose 5 ≤ S.card := hc
  rcases ramsey_binomial A symm 5 5 S hsize with h | h
  · exact no_shattered_hom symm hm hs hS true h
  · exact no_shattered_hom symm hm hs hS false h

end Ramsey


section Link

/-- The face-count rule on all four slots. For triple indicators of a simple
hypergraph it also holds on repeated slots: the sum is then either zero or two. -/
def CleanLaw (e : V → V → V → Fin 2) : Prop :=
  ∀ a b c d, W390SplitLink.Legal ((e a b c : ℕ) + e a b d + e a c d + e b c d)

def link (e : V → V → V → Fin 2) (p a b : V) : Bool := decide ((e p a b : ℕ) = 1)

private theorem bit_value {e : V → V → V → Fin 2} {p a b : V} {b' : Bool}
    (h : link e p a b = b') : (e p a b : ℕ) = b'.toNat := by
  cases b' with
  | true => exact of_decide_eq_true h
  | false =>
    have hne : ¬ (e p a b : ℕ) = 1 := of_decide_eq_false h
    have hlt := (e p a b).isLt
    change _ = 0
    omega

private theorem only_one {e : V → V → V → Fin 2} (hc : CleanLaw e) (p a b c : V)
    (h : (e p a b : ℕ) + e p a c + e p b c = 1) : (e a b c : ℕ) = 1 := by
  have hl := (hc p a b c).1
  rw [h] at hl
  have hlt := (e a b c).isLt
  omega

theorem clean_avoidsMatching {e : V → V → V → Fin 2} (hc : CleanLaw e) (p : V) :
    AvoidsMatching (link e p) := by
  intro a b c d hmatch
  obtain ⟨hab, hcd, hac, had, hbc, hbd⟩ := hmatch
  have bab : (e p a b : ℕ) = 1 := bit_value hab
  have bcd : (e p c d : ℕ) = 1 := bit_value hcd
  have bac : (e p a c : ℕ) = 0 := bit_value hac
  have bad : (e p a d : ℕ) = 0 := bit_value had
  have bbc : (e p b c : ℕ) = 0 := bit_value hbc
  have bbd : (e p b d : ℕ) = 0 := bit_value hbd
  have vabc := only_one hc p a b c (by rw [bab, bac, bbc])
  have vabd := only_one hc p a b d (by rw [bab, bad, bbd])
  have vacd := only_one hc p a c d (by rw [bac, bad, bcd])
  have vbcd := only_one hc p b c d (by rw [bbc, bbd, bcd])
  exact (hc a b c d).2 (by rw [vabc, vabd, vacd, vbcd])

theorem clean_avoidsSplit {e : V → V → V → Fin 2} (hc : CleanLaw e) (p : V)
    (symm : ∀ x y, link e p x y = link e p y x) : AvoidsSplit (link e p) := by
  intro a b c d x y hsplit
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hxy, hxa, hxb, hxc, hxd, hya, hyb, hyc, hyd⟩ := hsplit
  have bab : (e p a b : ℕ) = 1 := bit_value hab
  have bac : (e p a c : ℕ) = 1 := bit_value hac
  have bad : (e p a d : ℕ) = 1 := bit_value had
  have bax : (e p a x : ℕ) = 1 := bit_value ((symm a x).trans hxa)
  have bay : (e p a y : ℕ) = 0 := bit_value ((symm a y).trans hya)
  have bbc : (e p b c : ℕ) = 1 := bit_value hbc
  have bbd : (e p b d : ℕ) = 1 := bit_value hbd
  have bbx : (e p b x : ℕ) = 1 := bit_value ((symm b x).trans hxb)
  have bby : (e p b y : ℕ) = 0 := bit_value ((symm b y).trans hyb)
  have bcd : (e p c d : ℕ) = 1 := bit_value hcd
  have bcx : (e p c x : ℕ) = 0 := bit_value ((symm c x).trans hxc)
  have bcy : (e p c y : ℕ) = 1 := bit_value ((symm c y).trans hyc)
  have bdx : (e p d x : ℕ) = 0 := bit_value ((symm d x).trans hxd)
  have bdy : (e p d y : ℕ) = 1 := bit_value ((symm d y).trans hyd)
  have bxy : (e p x y : ℕ) = 0 := bit_value hxy
  let t : Fin 7 → V := ![p,a,b,c,d,x,y]
  let f : W390SplitLink.Faces := fun i j k => e (t i) (t j) (t k)
  have hlaw : W390SplitLink.LocallyClean f := fun i j k l _ _ _ => hc (t i) (t j) (t k) (t l)
  apply W390SplitLink.split_link_forbidden hlaw
  intro i j hi hij
  fin_cases i <;> fin_cases j <;>
    first
    | exfalso; revert hi hij; decide
    | dsimp [f, t, W390SplitLink.splitBit]; assumption

theorem clean_unshattered [DecidableEq V] {e : V → V → V → Fin 2} (hc : CleanLaw e) (p : V)
    (symm : ∀ x y, link e p x y = link e p y x) {S : Finset V} (hs : 252 ≤ S.card) :
    ¬ Shattered (link e p) S :=
  vc_bound symm (clean_avoidsMatching hc p) (clean_avoidsSplit hc p symm) hs

end Link

end W390LinkVC
