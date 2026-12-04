/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted Erdős 591 proof by @aliuyar1234,
lefttosolve2/open-math-agents commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The actual game, ordinal and triangle proofs are unchanged. The target-file import is replaced
with its public utilities and the exported theorem is named for this worker collection.
-/
import W19TwoPart1


namespace Erdos591Proof
open Ordinal
universe u

theorem liftNatPower (b : Ordinal.{0}) (n : ℕ) :
    lift.{u} (b ^ n) = (lift.{u} b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,lift_mul,ih]

theorem leOmegaPower {b x : Ordinal.{u}} (hb : 1 < b) :
    b ^ (ω : Ordinal) ≤ x ↔ ∀ n : ℕ, b ^ n ≤ x := by
  rw [(isNormal_opow hb).le_iff_forall_le isSuccLimit_omega0]
  constructor
  · intro h n
    simpa only [opow_natCast] using h n (natCast_lt_omega0 n)
  · intro h d hd
    obtain ⟨n,rfl⟩ := lt_omega0.mp hd
    simpa only [opow_natCast] using h n

theorem liftOmegaPower {b : Ordinal.{0}} (hb : 1 < b) :
    lift.{u} (b ^ (ω : Ordinal)) = (lift.{u} b) ^ (ω : Ordinal) := by
  have hb' : 1 < lift.{u} b := by simpa only [lift_one] using lift_lt.{u,0}.mpr hb
  apply le_antisymm
  · by_contra! h
    obtain ⟨c,hc,he⟩ := lt_lift_iff.mp h
    have hnc : ∃ n : ℕ, c < b ^ n := by
      by_contra! hn
      exact hc.not_ge ((leOmegaPower hb).mpr hn)
    obtain ⟨n,hn⟩ := hnc
    have h' := lift_lt.{u,0}.mpr hn
    rw [he,liftNatPower] at h'
    exact h'.not_ge ((leOmegaPower hb').mp le_rfl n)
  · apply (leOmegaPower hb').mpr
    intro n
    rw [← liftNatPower, lift_le]
    exact (leOmegaPower hb).mp le_rfl n

theorem liftedHeightTwoOrderType :
    typeLT (ULift.{u,0} (Word (Word ℕ))) = (ω : Ordinal.{u}) ^ ω ^ 2 := by
  rw [type_lt_ulift,heightTwoOrderType,sq,opow_mul,
    liftOmegaPower (one_lt_opow.mpr ⟨one_lt_omega0,omega0_ne_zero⟩),
    liftOmegaPower one_lt_omega0,lift_omega0,← opow_mul,sq]

end Erdos591Proof

namespace Erdos591Proof
open Ordinal

open Filter
end Erdos591Proof

namespace Erdos591Proof
open Ordinal Cardinal
universe v

-- Transport the concrete level construction to the universe of the upstream
-- graph, and distinguish the blue triangle from the equal-length red pairs.
theorem homogeneousOrdinalLevels
    (red blue : SimpleGraph ((ω : Ordinal.{v}) ^ ω ^ 2).ToType) (comp : IsCompl red blue) :
    (∃ s, blue.IsClique s ∧ #s = 3) ∨
      ∃ f : Word (Word ℕ) → ((ω : Ordinal.{v}) ^ ω ^ 2).ToType, StrictMono f ∧
        ∀ u v, u ≠ v → u.len = v.len → red.Adj (f u) (f v) := by
  classical
  obtain ⟨iso⟩ := type_eq.mp (liftedHeightTwoOrderType.{v}.trans (type_toType _).symm)
  let e (w : Word (Word ℕ)) := iso (ULift.up w)
  have he : StrictMono e := fun _ _ h => iso.map_rel_iff.mpr h
  by_cases free : blue.CliqueFree 3
  · right
    have free' : (blue.comap e).CliqueFree 3 := by
      intro s hs
      obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact free {e x,e y,e z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)
    obtain ⟨g,hg,hlev⟩ := homogeneousLevels _ free'
    refine ⟨e ∘ g,he.comp hg, fun u v huv hl => ?_⟩
    have hc : (red ⊔ blue).Adj (e (g u)) (e (g v)) := by
      rw [comp.codisjoint.eq_top]
      exact (he.comp hg).injective.ne huv
    exact hc.resolve_right (hlev u v hl)
  · left
    change ¬ ∀ s, ¬ blue.IsNClique 3 s at free
    push Not at free
    obtain ⟨s,hs⟩ := free
    refine ⟨(s : Set _), hs.1, ?_⟩
    simp [hs.2]

end Erdos591Proof

-- Nash-Williams on thin families, from the finite-cardinal Erdős 590 proof.
namespace Erdos591Proof.ThinFamilies
open Cardinal Ordinal Filter Set
open scoped Classical

def StrictSorted (l : List ℕ) : Prop := l.Pairwise (· < ·)

def ListAllIn (s : List ℕ) (B : Set ℕ) : Prop := ∀ x ∈ s, x ∈ B

lemma mem_le_list_sum : ∀ {s : List ℕ} {a : ℕ}, a ∈ s → a ≤ s.sum
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := mem_le_list_sum h'; simp; omega

lemma infinite_gt_nat {B : Set ℕ} (hB : B.Infinite) (x : ℕ) :
    { b ∈ B | x < b }.Infinite :=
  (hB.sdiff (Set.finite_le_nat x)).mono (fun _ h => ⟨h.1, not_le.mp h.2⟩)

lemma infinite_gt_list {B : Set ℕ} (hB : B.Infinite) (s : List ℕ) :
    { b ∈ B | ∀ a ∈ s, a < b }.Infinite :=
  (infinite_gt_nat hB s.sum).mono fun _ h =>
    ⟨h.1, fun _ ha => lt_of_le_of_lt (mem_le_list_sum ha) h.2⟩

def Accepts (F : Set (List ℕ)) (B : Set ℕ) (s : List ℕ) : Prop :=
  ∃ t ∈ F, t <+: s ∨ ∃ u, t = s ++ u ∧ ListAllIn u B

def StronglyAccepts (F : Set (List ℕ)) (B : Set ℕ) (s : List ℕ) : Prop :=
  ∀ C, C ⊆ B → C.Infinite → Accepts F C s

def Rejects (F : Set (List ℕ)) (B : Set ℕ) (s : List ℕ) : Prop :=
  ¬ Accepts F B s

def Decides (F : Set (List ℕ)) (B : Set ℕ) (s : List ℕ) : Prop :=
  StronglyAccepts F B s ∨ Rejects F B s

lemma accepts_mono {F : Set (List ℕ)} {B C : Set ℕ} {s : List ℕ}
    (hCB : C ⊆ B) (h : Accepts F C s) : Accepts F B s := by
  rcases h with ⟨t, htF, hpre | ⟨u, rfl, hu⟩⟩
  · exact ⟨t, htF, Or.inl hpre⟩
  · exact ⟨s ++ u, htF, Or.inr ⟨u, rfl, fun x hx => hCB (hu x hx)⟩⟩

lemma decides_mono {F : Set (List ℕ)} {B C : Set ℕ} {s : List ℕ}
    (hCB : C ⊆ B) (h : Decides F B s) : Decides F C s := by
  rcases h with hsa | hrej
  · exact Or.inl fun D hDC hDinf => hsa D (hDC.trans hCB) hDinf
  · exact Or.inr fun hacc => hrej (accepts_mono hCB hacc)

lemma exists_decides {F : Set (List ℕ)} {B : Set ℕ} (hB : B.Infinite) (s : List ℕ) :
    ∃ C, C ⊆ B ∧ C.Infinite ∧ Decides F C s := by
  by_cases hsa : StronglyAccepts F B s
  · exact ⟨B, Subset.rfl, hB, Or.inl hsa⟩
  · unfold StronglyAccepts at hsa
    push Not at hsa
    obtain ⟨C, hCB, hCinf, hrej⟩ := hsa
    exact ⟨C, hCB, hCinf, Or.inr hrej⟩

lemma exists_decides_list {F : Set (List ℕ)} :
    ∀ (L : List (List ℕ)) {B : Set ℕ}, B.Infinite →
      ∃ C, C ⊆ B ∧ C.Infinite ∧ ∀ s ∈ L, Decides F C s
  | [], B, hB => ⟨B, Subset.rfl, hB, fun _ h => by simp at h⟩
  | s :: L, B, hB => by
    obtain ⟨C₁, hC₁B, hC₁inf, hdec⟩ := exists_decides (F := F) hB s
    obtain ⟨C₂, hC₂C₁, hC₂inf, hL⟩ := exists_decides_list L hC₁inf
    refine ⟨C₂, hC₂C₁.trans hC₁B, hC₂inf, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | htL
    · exact decides_mono hC₂C₁ hdec
    · exact hL t htL

lemma accepts_iff_tail {F : Set (List ℕ)} (hF : ∀ t ∈ F, StrictSorted t)
    {B : Set ℕ} {s : List ℕ} :
    Accepts F B s ↔ Accepts F { b ∈ B | ∀ a ∈ s, a < b } s := by
  constructor
  · rintro ⟨t, htF, hpre | ⟨u, rfl, hu⟩⟩
    · exact ⟨t, htF, Or.inl hpre⟩
    · refine ⟨s ++ u, htF, Or.inr ⟨u, rfl, fun x hx => ⟨hu x hx, fun a ha => ?_⟩⟩⟩
      exact (List.pairwise_append.mp (hF (s ++ u) htF)).2.2 a ha x hx
  · exact accepts_mono (fun _ h => h.1)

lemma decides_of_tail {F : Set (List ℕ)} (hF : ∀ t ∈ F, StrictSorted t)
    {B C : Set ℕ} {s : List ℕ}
    (hsub : { b ∈ B | ∀ a ∈ s, a < b } ⊆ C) (hdec : Decides F C s) :
    Decides F B s := by
  rcases hdec with hsa | hrej
  · left
    intro D hDB hDinf
    have hDtail : { b ∈ D | ∀ a ∈ s, a < b }.Infinite := infinite_gt_list hDinf s
    have hacc := hsa { b ∈ D | ∀ a ∈ s, a < b }
      (fun x hx => hsub ⟨hDB hx.1, hx.2⟩) hDtail
    exact (accepts_iff_tail hF).mpr hacc
  · right
    intro hacc
    exact hrej (accepts_mono hsub ((accepts_iff_tail hF).mp hacc))

lemma sublist_of_strictSorted_mem {s t : List ℕ}
    (hs : StrictSorted s) (ht : StrictSorted t) (hsub : ∀ x ∈ s, x ∈ t) :
    List.Sublist s t := by
  induction t generalizing s with
  | nil =>
    cases s with
    | nil => exact List.Sublist.slnil
    | cons a _ => exact absurd (hsub a (by simp)) (by simp)
  | cons b t' ih =>
    have hb_lt : ∀ y ∈ t', b < y := (List.pairwise_cons.mp ht).1
    have ht' : StrictSorted t' := (List.pairwise_cons.mp ht).2
    cases s with
    | nil => exact List.nil_sublist _
    | cons a s' =>
      have ha_lt : ∀ y ∈ s', a < y := (List.pairwise_cons.mp hs).1
      have hs' : StrictSorted s' := (List.pairwise_cons.mp hs).2
      have ha_mem : a = b ∨ a ∈ t' := by simpa using hsub a (by simp)
      rcases ha_mem with rfl | ha_t'
      · refine List.Sublist.cons_cons a (ih hs' ht' ?_)
        intro y hy
        have hy_mem : y = a ∨ y ∈ t' := by simpa using hsub y (by simp [hy])
        rcases hy_mem with rfl | hy'
        · exact absurd (ha_lt y hy) (lt_irrefl _)
        · exact hy'
      · refine List.Sublist.cons b (ih hs ht' ?_)
        intro y hy
        have hy_mem : y = b ∨ y ∈ t' := by simpa using hsub y hy
        rcases hy_mem with hyb | hy'
        · have hba : b < a := hb_lt a ha_t'
          rw [hyb] at hy
          rcases List.mem_cons.mp hy with h | hys'
          · exact absurd (h ▸ hba) (lt_irrefl _)
          · exact absurd (ha_lt b hys') (by omega)
        · exact hy'

lemma nash_williams_diag {F : Set (List ℕ)} (hF : ∀ t ∈ F, StrictSorted t)
    {A : Set ℕ} (hA : A.Infinite) :
    ∃ B, B ⊆ A ∧ B.Infinite ∧ ∀ s, StrictSorted s → ListAllIn s B → Decides F B s := by
  obtain ⟨A₀, hA₀A, hA₀inf, hA₀dec⟩ := exists_decides (F := F) hA []
  let step : { p : List ℕ × Set ℕ //
      StrictSorted p.1 ∧ ListAllIn p.1 A ∧ p.2 ⊆ A ∧ p.2.Infinite ∧
      (∀ a ∈ p.1, ∀ b ∈ p.2, a < b) ∧ (∀ s ∈ p.1.sublists, Decides F p.2 s) } →
      { p : List ℕ × Set ℕ //
      StrictSorted p.1 ∧ ListAllIn p.1 A ∧ p.2 ⊆ A ∧ p.2.Infinite ∧
      (∀ a ∈ p.1, ∀ b ∈ p.2, a < b) ∧ (∀ s ∈ p.1.sublists, Decides F p.2 s) } := fun cur =>
    let x := Nat.nth (· ∈ cur.1.2) 0
    have hx_mem : x ∈ cur.1.2 := Nat.nth_mem_of_infinite cur.2.2.2.2.1 0
    let s' := cur.1.1 ++ [x]
    have htail_inf : { b ∈ cur.1.2 | x < b }.Infinite :=
      infinite_gt_nat cur.2.2.2.2.1 x
    let ex := exists_decides_list (F := F) s'.sublists htail_inf
    let C := Classical.choose ex
    let hC := Classical.choose_spec ex
    ⟨(s', C),
      by
        refine List.pairwise_append.mpr ⟨cur.2.1, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact cur.2.2.2.2.2.1 a ha x hx_mem,
      fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact cur.2.2.1 y h1
        · simp only [List.mem_singleton] at h2; subst h2; exact cur.2.2.2.1 hx_mem,
      fun y hy => cur.2.2.2.1 (hC.1 hy).1,
      hC.2.1,
      fun a ha b hb => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact lt_trans (cur.2.2.2.2.2.1 a h1 x hx_mem) (hC.1 hb).2
        · simp only [List.mem_singleton] at h2; subst h2; exact (hC.1 hb).2,
      hC.2.2⟩
  let seq : ℕ → { p : List ℕ × Set ℕ //
      StrictSorted p.1 ∧ ListAllIn p.1 A ∧ p.2 ⊆ A ∧ p.2.Infinite ∧
      (∀ a ∈ p.1, ∀ b ∈ p.2, a < b) ∧ (∀ s ∈ p.1.sublists, Decides F p.2 s) } :=
    Nat.rec ⟨([], A₀), List.Pairwise.nil, fun _ h => by simp at h, hA₀A, hA₀inf,
      fun _ h => by simp at h, fun s hs => by
        have : s = [] := by simpa using hs
        subst this; exact hA₀dec⟩ (fun _ cur => step cur)
  have hlen : ∀ n, (seq n).1.1.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show ((seq n).1.1 ++ [_]).length = n + 1
      simp [ih]
  have hpref : ∀ n, (seq n).1.1 <+: (seq (n + 1)).1.1 := fun n => ⟨[_], rfl⟩
  have hpref_le : ∀ {m n}, m ≤ n → (seq m).1.1 <+: (seq n).1.1 := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n _ ih => exact ih.trans (hpref n)
  have hA_anti : ∀ n, (seq (n + 1)).1.2 ⊆ (seq n).1.2 := by
    intro n y hy
    let cur := seq n
    let x := Nat.nth (· ∈ cur.1.2) 0
    have htail_inf : { b ∈ cur.1.2 | x < b }.Infinite :=
      infinite_gt_nat cur.2.2.2.2.1 x
    have hC := Classical.choose_spec
      (exists_decides_list (F := F) (cur.1.1 ++ [x]).sublists htail_inf)
    exact (hC.1 hy).1
  have hA_anti_le : ∀ {m n}, m ≤ n → (seq n).1.2 ⊆ (seq m).1.2 := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact Subset.rfl
    | succ n _ ih => exact (hA_anti n).trans ih
  let xseq : ℕ → ℕ := fun n => Nat.nth (· ∈ (seq n).1.2) 0
  have hx_in_next : ∀ n, (seq (n + 1)).1.1 = (seq n).1.1 ++ [xseq n] := fun _ => rfl
  have hx_mem_A : ∀ n, xseq n ∈ (seq n).1.2 := fun n =>
    Nat.nth_mem_of_infinite (seq n).2.2.2.2.1 0
  have hx_mono : StrictMono xseq := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have h1 : xseq n ∈ (seq (n + 1)).1.1 := by rw [hx_in_next]; simp
    exact (seq (n + 1)).2.2.2.2.2.1 (xseq n) h1 (xseq (n + 1)) (hx_mem_A (n + 1))
  have hseq_mem_iff : ∀ n y, y ∈ (seq n).1.1 ↔ ∃ k < n, xseq k = y := by
    intro n
    induction n with
    | zero => intro y; simp [seq]
    | succ n ih =>
      intro y
      rw [hx_in_next, List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨k, hk, rfl⟩ | rfl)
        · exact ⟨k, by omega, rfl⟩
        · exact ⟨n, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases hkn : k < n
        · exact Or.inl ⟨k, hkn, rfl⟩
        · have : k = n := by omega
          subst this; exact Or.inr rfl
  let B : Set ℕ := Set.range xseq
  have hB_sub_A : B ⊆ A := by
    rintro _ ⟨n, rfl⟩
    exact (seq n).2.2.2.1 (hx_mem_A n)
  have hB_inf : B.Infinite := Set.infinite_range_of_injective hx_mono.injective
  refine ⟨B, hB_sub_A, hB_inf, fun s hs_sort hs_B => ?_⟩
  by_cases hs_nil : s = []
  · subst hs_nil
    refine decides_of_tail hF (C := (seq 0).1.2) ?_ ((seq 0).2.2.2.2.2.2 [] (by simp))
    rintro _ ⟨⟨k, rfl⟩, _⟩
    exact hA_anti_le (Nat.zero_le k) (hx_mem_A k)
  · have hlast_mem : s.getLast hs_nil ∈ s := List.getLast_mem hs_nil
    obtain ⟨m, hm⟩ := hs_B _ hlast_mem
    have hs_in_seq : ∀ y ∈ s, y ∈ (seq (m + 1)).1.1 := by
      intro y hy
      obtain ⟨k, rfl⟩ := hs_B y hy
      have hkle : k ≤ m := by
        have hle_last : xseq k ≤ s.getLast hs_nil := by
          have : ∀ {L : List ℕ} (hne : L ≠ []), StrictSorted L → ∀ a ∈ L, a ≤ L.getLast hne := by
            intro L
            induction L with
            | nil => intro hne; exact absurd rfl hne
            | cons a t ihL =>
              intro _ hst x hx
              cases t with
              | nil =>
                simp only [List.mem_singleton] at hx
                simp [hx]
              | cons b t' =>
                have hab : a < b := (List.pairwise_cons.mp hst).1 b (by simp)
                have hst' : StrictSorted (b :: t') := (List.pairwise_cons.mp hst).2
                have hgl : (a :: b :: t').getLast (List.cons_ne_nil _ _) =
                    (b :: t').getLast (List.cons_ne_nil _ _) := rfl
                rw [hgl]
                rcases List.mem_cons.mp hx with rfl | hxt
                · exact le_trans (le_of_lt hab) (ihL _ hst' b (by simp))
                · exact ihL _ hst' x hxt
          exact this hs_nil hs_sort (xseq k) hy
        rw [← hm] at hle_last
        exact hx_mono.le_iff_le.mp hle_last
      exact (hseq_mem_iff (m + 1) (xseq k)).mpr ⟨k, by omega, rfl⟩
    have hsublist : s ∈ (seq (m + 1)).1.1.sublists :=
      List.mem_sublists.mpr (sublist_of_strictSorted_mem hs_sort (seq (m + 1)).2.1 hs_in_seq)
    refine decides_of_tail hF (C := (seq (m + 1)).1.2) ?_
      ((seq (m + 1)).2.2.2.2.2.2 s hsublist)
    rintro _ ⟨⟨k, rfl⟩, hgt⟩
    have hmk : m + 1 ≤ k := by
      have hlt : xseq m < xseq k := hm ▸ hgt _ hlast_mem
      have := hx_mono.lt_iff_lt.mp hlt
      omega
    exact hA_anti_le hmk (hx_mem_A k)

lemma nash_williams_finite_bad {F : Set (List ℕ)} {B : Set ℕ} {s : List ℕ}
    (hsa : StronglyAccepts F B s) :
    { n ∈ B | (∀ a ∈ s, a < n) ∧ Rejects F B (s ++ [n]) }.Finite := by
  by_contra hinf
  let C := { n ∈ B | (∀ a ∈ s, a < n) ∧ Rejects F B (s ++ [n]) }
  have hCinf : C.Infinite := hinf
  have hCB : C ⊆ B := fun _ h => h.1
  obtain ⟨t, htF, hpre | ⟨u, rfl, hu⟩⟩ := hsa C hCB hCinf
  · obtain ⟨n, hn⟩ := hCinf.nonempty
    exact hn.2.2 ⟨t, htF, Or.inl (hpre.trans ⟨[n], rfl⟩)⟩
  · cases u with
    | nil =>
      obtain ⟨n, hn⟩ := hCinf.nonempty
      simp only [List.append_nil] at htF
      exact hn.2.2 ⟨s, htF, Or.inl ⟨[n], rfl⟩⟩
    | cons n u' =>
      have hnC : n ∈ C := hu n (by simp)
      refine hnC.2.2 ⟨s ++ n :: u', htF, Or.inr ⟨u', by simp, fun x hx => hCB (hu x (by simp [hx]))⟩⟩

theorem nash_williams (F : Set (List ℕ)) (hF_sort : ∀ s ∈ F, StrictSorted s)
    (hF_thin : ∀ s ∈ F, ∀ t ∈ F, s <+: t → s = t)
    (c : List ℕ → Bool) (A : Set ℕ) (hA : A.Infinite) :
    ∃ (b : Bool) (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧
      ∀ s ∈ F, ListAllIn s B → c s = b := by
  let F₀ : Set (List ℕ) := { s ∈ F | c s = false }
  have hF₀_sort : ∀ s ∈ F₀, StrictSorted s := fun s hs => hF_sort s hs.1
  obtain ⟨B, hBA, hBinf, hBdec⟩ := nash_williams_diag hF₀_sort hA
  rcases hBdec [] List.Pairwise.nil (fun _ h => by simp at h) with hsa0 | hrej0
  · -- Strongly accepts `[]`: build infinite `H ⊆ B` where every strictly sorted `s ⊆ H` is strongly accepted
    let step : { L : List ℕ // StrictSorted L ∧ ListAllIn L B ∧
        ∀ s ∈ L.sublists, StronglyAccepts F₀ B s } →
        { L : List ℕ // StrictSorted L ∧ ListAllIn L B ∧
        ∀ s ∈ L.sublists, StronglyAccepts F₀ B s } := fun cur =>
      let bad : Set ℕ :=
        { n : ℕ | ¬ ∀ a ∈ cur.1, a < n } ∪
        ⋃ s ∈ cur.1.sublists, { n ∈ B | (∀ a ∈ s, a < n) ∧ Rejects F₀ B (s ++ [n]) }
      have hbad_fin : bad.Finite := by
        refine Set.Finite.union ?_ ?_
        · refine (Set.finite_le_nat cur.1.sum).subset fun n hn => ?_
          push Not at hn
          obtain ⟨a, ha, han⟩ := hn
          have ham := mem_le_list_sum ha
          show n ≤ cur.1.sum
          omega
        · refine (cur.1.sublists.finite_toSet).biUnion fun s hs =>
            nash_williams_finite_bad (cur.2.2.2 s hs)
      have hgood : (B \ bad).Nonempty := (hBinf.sdiff hbad_fin).nonempty
      let x := Classical.choose hgood
      have hx : x ∈ B ∧ x ∉ bad := Classical.choose_spec hgood
      have hx_gt : ∀ a ∈ cur.1, a < x := by
        by_contra h
        exact hx.2 (Or.inl h)
      ⟨cur.1 ++ [x],
        List.pairwise_append.mpr ⟨cur.2.1, List.pairwise_singleton _ _, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; exact hx_gt a ha⟩,
        fun y hy => by
          rcases List.mem_append.mp hy with h1 | h2
          · exact cur.2.2.1 y h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hx.1,
        fun s hs => by
          have hsub : List.Sublist s (cur.1 ++ [x]) := List.mem_sublists.mp hs
          by_cases hx_in : x ∈ s
          · -- `x` is the last element of `s`, so `s = s' ++ [x]` with `s' <+ cur.1`
            have hs_sort : StrictSorted s :=
              (List.pairwise_append.mpr ⟨cur.2.1, List.pairwise_singleton _ _, fun a ha b hb => by
                simp only [List.mem_singleton] at hb; subst hb; exact hx_gt a ha⟩).sublist hsub
            have hs_ne : s ≠ [] := List.ne_nil_of_mem hx_in
            have hlast : s.getLast hs_ne = x := by
              have hle1 : x ≤ s.getLast hs_ne := by
                have hgl_mem : s.getLast hs_ne ∈ s := List.getLast_mem hs_ne
                have : ∀ {L : List ℕ} (hne : L ≠ []), StrictSorted L → ∀ a ∈ L, a ≤ L.getLast hne := by
                  intro L
                  induction L with
                  | nil => intro hne; exact absurd rfl hne
                  | cons a t ihL =>
                    intro _ hst u hu
                    cases t with
                    | nil => simp only [List.mem_singleton] at hu; simp [hu]
                    | cons b t' =>
                      have hab : a < b := (List.pairwise_cons.mp hst).1 b (by simp)
                      have hst' : StrictSorted (b :: t') := (List.pairwise_cons.mp hst).2
                      have hgl : (a :: b :: t').getLast (List.cons_ne_nil _ _) =
                          (b :: t').getLast (List.cons_ne_nil _ _) := rfl
                      rw [hgl]
                      rcases List.mem_cons.mp hu with rfl | hut
                      · exact le_trans (le_of_lt hab) (ihL _ hst' b (by simp))
                      · exact ihL _ hst' u hut
                exact this hs_ne hs_sort x hx_in
              have hle2 : s.getLast hs_ne ≤ x := by
                have hmem := hsub.subset (List.getLast_mem hs_ne)
                rcases List.mem_append.mp hmem with h1 | h2
                · exact le_of_lt (hx_gt _ h1)
                · simp only [List.mem_singleton] at h2; omega
              omega
            let s' := s.dropLast
            have hs_eq : s = s' ++ [x] := by
              rw [← hlast]
              exact (List.dropLast_append_getLast hs_ne).symm
            have hs'_lt : ∀ a ∈ s', a < x := by
              intro a ha
              have hp := List.pairwise_append.mp (hs_eq ▸ hs_sort)
              exact hp.2.2 a ha x (by simp)
            have hs'_sub : List.Sublist s' cur.1 := by
              refine sublist_of_strictSorted_mem (List.pairwise_append.mp (hs_eq ▸ hs_sort)).1 cur.2.1 ?_
              intro a ha
              have hmem := hsub.subset (hs_eq ▸ List.mem_append_left [x] ha)
              rcases List.mem_append.mp hmem with h1 | h2
              · exact h1
              · simp only [List.mem_singleton] at h2
                exact absurd (h2 ▸ hs'_lt a ha) (lt_irrefl _)
            have hs'_mem_sub : s' ∈ cur.1.sublists := List.mem_sublists.mpr hs'_sub
            have hdec_s := hBdec s hs_sort (fun y hy => by
              rcases List.mem_append.mp (hsub.subset hy) with h1 | h2
              · exact cur.2.2.1 y h1
              · simp only [List.mem_singleton] at h2; subst h2; exact hx.1)
            rcases hdec_s with hsa_s | hrej_s
            · exact hsa_s
            · exfalso
              apply hx.2
              right
              exact Set.mem_iUnion₂.mpr ⟨s', hs'_mem_sub, hx.1, hs'_lt, hs_eq ▸ hrej_s⟩
          · have hs_sub : List.Sublist s cur.1 := by
              have hs_sort : StrictSorted s :=
                (List.pairwise_append.mpr ⟨cur.2.1, List.pairwise_singleton _ _, fun a ha b hb => by
                  simp only [List.mem_singleton] at hb; subst hb; exact hx_gt a ha⟩).sublist hsub
              refine sublist_of_strictSorted_mem hs_sort cur.2.1 ?_
              intro a ha
              rcases List.mem_append.mp (hsub.subset ha) with h1 | h2
              · exact h1
              · simp only [List.mem_singleton] at h2
                exact absurd (h2 ▸ ha) hx_in
            exact cur.2.2.2 s (List.mem_sublists.mpr hs_sub)⟩
    let chain : ℕ → { L : List ℕ // StrictSorted L ∧ ListAllIn L B ∧
        ∀ s ∈ L.sublists, StronglyAccepts F₀ B s } :=
      Nat.rec ⟨[], List.Pairwise.nil, fun _ h => by simp at h, fun s hs => by
        have : s = [] := by simpa using hs
        subst this; exact hsa0⟩ (fun _ cur => step cur)
    have hlen : ∀ n, (chain n).1.length = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show ((chain n).1 ++ [_]).length = n + 1
        simp [ih]
    let H : Set ℕ := ⋃ n, { x | x ∈ (chain n).1 }
    have hH_sub_B : H ⊆ B := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      exact (chain n).2.2.1 x hxn
    have hH_inf : H.Infinite := by
      intro hfin
      have hcard : ∀ n, n ≤ hfin.toFinset.card := by
        intro n
        have hsub : (chain n).1.toFinset ⊆ hfin.toFinset := by
          intro x hx
          rw [Set.Finite.mem_toFinset]
          exact Set.mem_iUnion.mpr ⟨n, List.mem_toFinset.mp hx⟩
        have hnodup : (chain n).1.Nodup := (chain n).2.1.imp ne_of_lt
        calc n = (chain n).1.length := (hlen n).symm
          _ = (chain n).1.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
          _ ≤ hfin.toFinset.card := Finset.card_le_card hsub
      exact absurd (hcard (hfin.toFinset.card + 1)) (by omega)
    have hchain_mono : ∀ {m n}, m ≤ n → ∀ x ∈ (chain m).1, x ∈ (chain n).1 := by
      intro m n h
      induction n, h using Nat.le_induction with
      | base => intro _ hx; exact hx
      | succ n _ ih =>
        intro x hx
        show x ∈ (chain n).1 ++ [_]
        exact List.mem_append_left _ (ih x hx)
    refine ⟨false, H, hH_sub_B.trans hBA, hH_inf, fun s hsF hsH => ?_⟩
    -- Find `N` containing all elements of `s`
    have hexN : ∀ {L : List ℕ}, ListAllIn L H → ∃ N, ∀ x ∈ L, x ∈ (chain N).1 := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, fun _ h => by simp at h⟩
      | cons a t ihL =>
        intro hL
        obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hL a (by simp))
        obtain ⟨n₂, hn₂⟩ := ihL (fun x hx => hL x (by simp [hx]))
        refine ⟨max n₁ n₂, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hchain_mono (le_max_left n₁ n₂) _ hn₁
        · exact hchain_mono (le_max_right n₁ n₂) _ (hn₂ x hxt)
    obtain ⟨N, hN⟩ := hexN hsH
    have hs_sub : s ∈ (chain N).1.sublists :=
      List.mem_sublists.mpr (sublist_of_strictSorted_mem (hF_sort s hsF) (chain N).2.1 hN)
    have hsa_s := (chain N).2.2.2 s hs_sub
    obtain ⟨t, htF₀, hpre | ⟨u, rfl, _⟩⟩ := hsa_s B Subset.rfl hBinf
    · have hts : t = s := hF_thin t htF₀.1 s hsF hpre
      rw [← hts]
      exact htF₀.2
    · have hst : s = s ++ u := hF_thin s hsF (s ++ u) htF₀.1 ⟨u, rfl⟩
      rw [hst]
      exact htF₀.2
  · refine ⟨true, B, hBA, hBinf, fun s hsF hsB => ?_⟩
    by_contra hne
    have hfalse : c s = false := by cases h : c s <;> simp_all
    exact hrej0 ⟨s, ⟨hsF, hfalse⟩, Or.inr ⟨s, by simp, hsB⟩⟩

-- Each finite pattern has its own threshold in a single increasing sequence.
theorem simultaneous (F : ℕ → Set (List ℕ)) (color : ℕ → List ℕ → Bool)
    (sorted : ∀ n s, s ∈ F n → StrictSorted s)
    (thin : ∀ n s, s ∈ F n → ∀ t ∈ F n, s <+: t → s = t)
    (A : Set ℕ) (hA : A.Infinite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f ⊆ A ∧ ∃ b : ℕ → Bool,
      ∀ n s, s ∈ F n → ListAllIn s (f '' Set.Ici n) → color n s = b n := by
  let Domain := {s : Set ℕ // s.Infinite}
  have step (n : ℕ) (S : Domain) :
      ∃ (T : Domain) (b : Bool), T.val ⊆ S.val ∧
        ∀ s ∈ F n, ListAllIn s T.val → color n s = b := by
    obtain ⟨b,T,hT,hTi,hom⟩ := nash_williams (F n) (sorted n) (thin n) (color n) S.val S.property
    exact ⟨⟨T,hTi⟩,b,hT,hom⟩
  choose next colorOf subset hom using step
  let chain : ℕ → Domain := Nat.rec ⟨A,hA⟩ next
  have nested : Antitone (fun n => (chain n).val) :=
    antitone_nat_of_succ_le fun n => subset n (chain n)
  have chooseLarge (n lower : ℕ) : ∃ k, k ∈ (chain (n+1)).val ∧ lower < k :=
    (chain (n+1)).property.exists_gt lower
  choose large memLarge gtLarge using chooseLarge
  let f : ℕ → ℕ := Nat.rec (large 0 0) fun n k => large (n+1) k
  have mem (n : ℕ) : f n ∈ (chain (n+1)).val := by
    cases n with
    | zero => exact memLarge 0 0
    | succ n => exact memLarge (n+1) (f n)
  refine ⟨f,strictMono_nat_of_lt_succ (fun n => gtLarge (n+1) (f n)),?_,
    fun n => colorOf n (chain n),?_⟩
  · rintro _ ⟨k,rfl⟩
    exact nested (Nat.zero_le (k+1)) (mem k)
  · intro n s hs hin
    apply hom n (chain n) s hs
    intro i hi
    obtain ⟨k,hk,rfl⟩ := hin i hi
    exact nested (Nat.succ_le_succ hk) (mem k)

end Erdos591Proof.ThinFamilies
