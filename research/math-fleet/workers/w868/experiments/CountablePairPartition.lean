import W868Draft.CompletePalette
import Mathlib.Data.Set.Countable

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

namespace W868.CountablePairPartition
open W868.CompletePalette
section Ordered
variable {V : Type*} [LinearOrder V] [WellFoundedLT V] (c : V → V → ℕ)

abbrev History (x : V) := {i : V // pivot c x i}

/-- An order-preserving matching of two labelled pivot histories fixes their
underlying positions. Labels may repeat arbitrarily often. -/
theorem matching_fixed {x y : V} (R : V → V → Prop)
    (data : ∀ a b, R a b → pivot c x a ∧ pivot c y b ∧ c a x = c b y)
    (forth : ∀ a, pivot c x a → ∃ b, R a b)
    (back : ∀ b, pivot c y b → ∃ a, R a b)
    (order : ∀ {a b d e}, R a b → R d e → (a < d ↔ b < e))
    (a b : V) (rel : R a b) : a = b := by
  revert b
  refine (wellFounded_lt : WellFounded ((· < ·) : V → V → Prop)).induction
    (C := fun t => ∀ b, R t b → t = b) a ?_
  intro a ih b r
  have info := data a b r
  rcases lt_trichotomy a b with ab | eq | ba
  · have py : pivot c y a := (pivot_iff c a y).mpr ⟨ab.trans ((pivot_iff c b y).mp info.2.1).1, by
      intro z za pz
      obtain ⟨p,rp⟩ := back z pz
      have pa := (order rp r).mpr (za.trans ab)
      have ez := ih p pa z rp
      subst p
      exact (((pivot_iff c a x).mp info.1).2 z za (data z z rp).1).trans (data z z rp).2.2⟩
    obtain ⟨p,rp⟩ := back a py
    have pa := (order rp r).mpr ab
    exact False.elim (pa.ne (ih p pa a rp))
  · exact eq
  · have px : pivot c x b := (pivot_iff c b x).mpr ⟨ba.trans ((pivot_iff c a x).mp info.1).1, by
      intro z zb pz
      obtain ⟨p,rp⟩ := forth z pz
      have ez := ih z (zb.trans ba) p rp
      subst p
      exact (((pivot_iff c b y).mp info.2.1).2 z zb (data z z rp).2.1).trans
        (data z z rp).2.2.symm⟩
    obtain ⟨p,rp⟩ := forth b px
    have pb := (order rp r).mp ba
    exact False.elim (pb.ne (ih b ba p rp).symm)

theorem matching_endpoints {x y : V} (R : V → V → Prop)
    (data : ∀ a b, R a b → pivot c x a ∧ pivot c y b ∧ c a x = c b y)
    (forth : ∀ a, pivot c x a → ∃ b, R a b)
    (back : ∀ b, pivot c y b → ∃ a, R a b)
    (order : ∀ {a b d e}, R a b → R d e → (a < d ↔ b < e)) : x = y := by
  have fixed := matching_fixed c R data forth back @order
  have both (s : V) : pivot c x s ↔ pivot c y s := by
    constructor
    · intro h
      obtain ⟨b,r⟩ := forth s h
      simpa only [← fixed s b r] using (data s b r).2.1
    · intro h
      obtain ⟨a,r⟩ := back s h
      simpa only [fixed a s r] using (data a s r).1
  have lab (s : V) (hs : pivot c x s) : c s x = c s y := by
    obtain ⟨b,r⟩ := forth s hs
    simpa only [← fixed s b r] using (data s b r).2.2
  rcases lt_trichotomy x y with xy | eq | yx
  · have p : pivot c y x := (pivot_iff c x y).mpr ⟨xy, by
      intro s _ hy
      exact lab s ((both s).mpr hy)⟩
    exact False.elim ((lt_irrefl x) (((pivot_iff c x x).mp ((both x).mpr p)).1))
  · exact eq
  · have p : pivot c x y := (pivot_iff c y x).mpr ⟨yx, by
      intro s _ hx
      exact (lab s hx).symm⟩
    exact False.elim ((lt_irrefl y) (((pivot_iff c y y).mp ((both y).mp p)).1))

variable (slot : (x : V) → History c x → ℕ)

def op (x : V) (n m : ℕ) : Prop :=
  ∃ a b : History c x, slot x a = n ∧ slot x b = m ∧ a.val < b.val

def lp (x : V) (n k : ℕ) : Prop :=
  ∃ a : History c x, slot x a = n ∧ c a.val x = k

theorem codes_determine (inj : ∀ x, Function.Injective (slot x)) {x y : V}
    (eqO : ∀ n m, op c slot x n m ↔ op c slot y n m)
    (eqL : ∀ n k, lp c slot x n k ↔ lp c slot y n k) : x = y := by
  let R (a b : V) := ∃ (pa : pivot c x a) (pb : pivot c y b), slot x ⟨a,pa⟩ = slot y ⟨b,pb⟩
  apply matching_endpoints c R
  · intro a b r
    obtain ⟨pa,pb,eq⟩ := r
    have lx : lp c slot x (slot x ⟨a,pa⟩) (c a x) := ⟨⟨a,pa⟩,rfl,rfl⟩
    obtain ⟨p,sp,col⟩ := (eqL _ _).mp lx
    have pe : p = ⟨b,pb⟩ := inj y (sp.trans eq)
    exact ⟨pa,pb,by simpa only [pe] using col.symm⟩
  · intro a pa
    have lx : lp c slot x (slot x ⟨a,pa⟩) (c a x) := ⟨⟨a,pa⟩,rfl,rfl⟩
    obtain ⟨p,sp,_⟩ := (eqL _ _).mp lx
    exact ⟨p.val,pa,p.property,sp.symm⟩
  · intro b pb
    have ly : lp c slot y (slot y ⟨b,pb⟩) (c b y) := ⟨⟨b,pb⟩,rfl,rfl⟩
    obtain ⟨p,sp,_⟩ := (eqL _ _).mpr ly
    exact ⟨p.val,p.property,pb,sp⟩
  · intro a b d e rab rde
    obtain ⟨pa,pb,sab⟩ := rab
    obtain ⟨pd,pe,sde⟩ := rde
    constructor
    · intro ad
      have ox : op c slot x (slot x ⟨a,pa⟩) (slot x ⟨d,pd⟩) := ⟨⟨a,pa⟩,⟨d,pd⟩,rfl,rfl,ad⟩
      obtain ⟨j,k,sj,sk,jk⟩ := (eqO _ _).mp ox
      have ej : j = ⟨b,pb⟩ := inj y (sj.trans sab)
      have ek : k = ⟨e,pe⟩ := inj y (sk.trans sde)
      simpa only [ej,ek] using jk
    · intro be
      have oy : op c slot y (slot y ⟨b,pb⟩) (slot y ⟨e,pe⟩) := ⟨⟨b,pb⟩,⟨e,pe⟩,rfl,rfl,be⟩
      obtain ⟨j,k,sj,sk,jk⟩ := (eqO _ _).mpr oy
      have ej : j = ⟨a,pa⟩ := inj x (sj.trans sab.symm)
      have ek : k = ⟨d,pd⟩ := inj x (sk.trans sde.symm)
      simpa only [ej,ek] using jk

theorem encode_countable_histories (small : ∀ x, Countable (History c x)) :
    Nonempty (V ↪ (ℕ → Bool)) := by
  classical
  have existsSlot (x : V) : ∃ f : History c x → ℕ, Function.Injective f := by
    let : Countable (History c x) := small x
    exact exists_injective_nat _
  choose sl isl using existsSlot
  let test (x : V) (k n m : ℕ) := if k = 0 then op c sl x n m else lp c sl x n m
  let tag (x : V) (b : ℕ) := decide (test x b.unpair.1 b.unpair.2.unpair.1 b.unpair.2.unpair.2)
  refine ⟨⟨tag, ?_⟩⟩
  intro x y same
  have ht (k n m : ℕ) : test x k n m ↔ test y k n m := by
    have e : decide (test x k n m) = decide (test y k n m) := by
      simpa only [tag,Nat.unpair_pair] using congrFun same (Nat.pair k (Nat.pair n m))
    have h : decide (test x k n m) = true ↔ decide (test y k n m) = true := by rw [e]
    simpa only [decide_eq_true_eq] using h
  apply codes_determine c sl isl
  · intro n m
    simpa [test] using ht 0 n m
  · intro n m
    simpa [test] using ht 1 n m
end Ordered

/-- The countable-colour pair partition theorem: above the continuum, an
arbitrary symmetric countable edge colouring has an uncountable monochromatic
clique. No finite or infinite Ramsey theorem is invoked. -/
theorem uncountable_monochromatic {V : Type*} (large : ¬ Nonempty (V ↪ (ℕ → Bool)))
    (c : V → V → ℕ) (sym : ∀ x y, c x y = c y x) :
    ∃ n : ℕ, ∃ T : Set V, ¬ T.Countable ∧ T.Pairwise (fun x y => c x y = n) := by
  classical
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let : WellFoundedLT V := by
    have wf : WellFounded ((· < ·) : V → V → Prop) := WellOrderingRel.isWellOrder.wf
    exact ⟨by solve_by_elim [wf.apply]⟩
  let fibre (y : V) (n : ℕ) : Set V := {i | pivot c y i ∧ c i y = n}
  by_cases h : ∀ y n, (fibre y n).Countable
  · apply False.elim
    apply large
    apply encode_countable_histories c
    intro y
    have pc : {i | pivot c y i}.Countable := (Set.countable_iUnion (h y)).mono (by
      intro i hi
      exact Set.mem_iUnion.mpr ⟨c i y,hi,rfl⟩)
    exact pc.to_subtype
  · obtain ⟨y,n,hn⟩ : ∃ y n, ¬ (fibre y n).Countable := by
      by_contra no
      apply h
      intro y n
      by_contra hn
      exact no ⟨y,n,hn⟩
    refine ⟨n,fibre y n,hn,?_⟩
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with ij | ji
    · exact (((pivot_iff c j y).mp hj.1).2 i ij hi.1).trans hi.2
    · exact (sym i j).trans ((((pivot_iff c i y).mp hi.1).2 j ji hj.1).trans hj.2)

#print axioms W868.CountablePairPartition.matching_fixed
#print axioms W868.CountablePairPartition.codes_determine
#print axioms W868.CountablePairPartition.encode_countable_histories
#print axioms W868.CountablePairPartition.uncountable_monochromatic
end W868.CountablePairPartition
