import TwinsTree

/-! # Ordered complete cubic trees of radius three -/
namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def up (j : Fin 6) : Fin 3 := ⟨j.val / 2, by omega⟩
def down (k : Fin 12) : Fin 6 := ⟨k.val / 2, by omega⟩
def bit6 (j : Fin 6) : Fin 2 := ⟨j.val % 2, by omega⟩
def bit12 (k : Fin 12) : Fin 2 := ⟨k.val % 2, by omega⟩

theorem ordered {n : ℕ} (S : Finset V) (hn : S.card = n + 1)
    (z : V) (keep : Prop) (hz : keep → z ∈ S) :
    ∃ a : Fin (n+1) → V, Function.Injective a ∧ (∀ i, a i ∈ S) ∧ (keep → a 0 = z) := by
  classical
  have hc : Fintype.card (Fin (n+1)) = Fintype.card (↥S) := by
    rw [Fintype.card_fin, Fintype.card_coe, hn]
  let e := Fintype.equivOfCardEq hc
  by_cases hk : keep
  · let j := e.symm ⟨z, hz hk⟩
    let f := (Equiv.swap 0 j).trans e
    refine ⟨fun i => (f i).val, fun i k he => f.injective (Subtype.ext he),
      fun i => (f i).property, fun _ => ?_⟩
    change (e (Equiv.swap 0 j 0)).val = z
    rw [Equiv.swap_apply_left]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz hk⟩)
  · exact ⟨fun i => (e i).val, fun i k he => e.injective (Subtype.ext he),
      fun i => (e i).property, fun bad => (hk bad).elim⟩

variable {R : Inc} {x z : V}

theorem children (h : ValidInc 35 R) (x y z : V) (xy : R x y = true)
    (keep : Prop) (hz : keep → R x z = true ∧ z ≠ y) :
    ∃ a : Fin 2 → V, Function.Injective a ∧
      (∀ i, R x (a i) = true ∧ a i ≠ y) ∧ (keep → a 0 = z) := by
  let S := univ.filter fun j => R x j = true
  have hy : y ∈ S := mem_filter.mpr ⟨mem_univ _, xy⟩
  have cnt : (S.erase y).card = 1 + 1 := by
    rw [card_erase_of_mem hy, show S.card = 3 from h.rows x]
  obtain ⟨a, inj, inside, base⟩ := ordered (S.erase y) cnt z keep
    (fun hkeep => mem_erase.mpr ⟨(hz hkeep).2, mem_filter.mpr ⟨mem_univ _, (hz hkeep).1⟩⟩)
  refine ⟨a, inj, ?_, base⟩
  intro i
  have e := mem_erase.mp (inside i)
  exact ⟨(mem_filter.mp e.2).2, e.1⟩

structure Branches (R : Inc) (x : V) where
  a : Fin 3 → V
  b : Fin 6 → V
  c : Fin 12 → V
  first : ∀ i, R x (a i) = true
  second : ∀ j, R (b j) (a (up j)) = true
  third : ∀ k, R (b (down k)) (c k) = true
  ai : Function.Injective a
  bi : Function.Injective b
  ci : Function.Injective c
  root : ∀ j, b j ≠ x
  diff : ∀ i k, a i ≠ c k

def Begins (R : Inc) (x u v w : V) : Prop :=
  R x u = true ∧ R v u = true ∧ v ≠ x ∧ R v w = true ∧ w ≠ u

def PrefixRule (t : Branches R x) (u v w : V) (keep : Prop) : Prop :=
  keep → t.a 0 = u ∧ t.b 0 = v ∧ t.c 0 = w

theorem grow (h : ValidInc 35 R) (x u v w : V) (keep : Prop)
    (data : keep → Begins R x u v w) :
    ∃ t : Branches R x, PrefixRule t u v w keep := by
  obtain ⟨a, ai, ha, a0⟩ := ordered (n := 2)
    (univ.filter fun j => R x j = true) (h.rows x) u keep
    (fun hk => mem_filter.mpr ⟨mem_univ _, (data hk).1⟩)
  have ea (i : Fin 3) := (mem_filter.mp (ha i)).2
  have two (i : Fin 3) := children h.transpose (a i) x v (ea i) (keep ∧ i = 0) (by
    rintro ⟨hk, rfl⟩
    rw [a0 hk]
    exact ⟨(data hk).2.1, (data hk).2.2.1⟩)
  choose f fi hf f0 using two
  let b (j : Fin 6) := f (up j) (bit6 j)
  have eb (j : Fin 6) : R (b j) (a (up j)) = true := (hf _ _).1
  have bx (j : Fin 6) : b j ≠ x := (hf _ _).2
  have b0 (hk : keep) : b 0 = v := f0 0 ⟨hk, rfl⟩
  have bi : Function.Injective b := by
    intro j k eq
    have h1 := eb k
    rw [← eq] at h1
    have uv := ai (h.pair _ _ _ _ (bx j) (eb j) (ea _) h1 (ea _))
    change f (up j) (bit6 j) = f (up k) (bit6 k) at eq
    rw [uv] at eq
    have bad := fi _ eq
    have aux : ∀ j k, up j = up k → bit6 j = bit6 k → j = k := by decide
    exact aux j k uv bad
  have three (j : Fin 6) := children h (b j) (a (up j)) w (eb j) (keep ∧ j = 0) (by
    rintro ⟨hk, rfl⟩
    change R (b 0) w = true ∧ w ≠ a 0
    rw [a0 hk, b0 hk]
    exact (data hk).2.2.2)
  choose g gi hg g0 using three
  let c (k : Fin 12) := g (down k) (bit12 k)
  have ec (k : Fin 12) : R (b (down k)) (c k) = true := (hg _ _).1
  have diff (i : Fin 3) (k : Fin 12) : a i ≠ c k := by
    intro eq
    have ex := ea i
    rw [eq] at ex
    exact (hg (down k) (bit12 k)).2
      (h.pair _ _ _ _ (bx _) (ec k) ex (eb _) (ea _))
  have ci : Function.Injective c := by
    intro k l eq
    have t := ec l
    rw [← eq] at t
    have uv : down k = down l := by
      by_contra ne
      exact h.no_6cycle (bi.ne ne) (bx _) (bx _) (diff _ k).symm
        (ec k) t (eb _) (ea _) (ea _) (eb _)
    change g (down k) (bit12 k) = g (down l) (bit12 l) at eq
    rw [uv] at eq
    have bad := gi _ eq
    have aux : ∀ j k, down j = down k → bit12 j = bit12 k → j = k := by decide
    exact aux k l uv bad
  exact ⟨⟨a,b,c,ea,eb,ec,ai,bi,ci,bx,diff⟩,
    fun hk => ⟨a0 hk, b0 hk, g0 0 ⟨hk,rfl⟩⟩⟩

end Cage70.Twins

#print axioms Cage70.Twins.grow
