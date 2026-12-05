import OMAReductions.R_Green69_green_69_R5
import Mathlib

/-!
The parent reduction of @julianibarz chooses one triple from each rich line.
We retain enough information about each representative to allow every permutation
of its vertices. In particular, any two vertices recover the original line.
-/

namespace Green69Fleet

open scoped Finset

private abbrev Plane := ℝ × ℝ

private theorem injective_three {α : Type*} {f : Fin 3 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem rich_line_representative (A : Finset Plane) (L : AffineSubspace ℝ Plane)
    (hL : L ∈ Green69.tripleLines A) :
    ∃ f : Fin 3 → ↥A, Function.Injective f ∧
      (∀ i, (f i).val ∈ L) ∧
      ∀ i j, i ≠ j → line[ℝ, (f i).val, (f j).val] = L := by
  classical
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzline, rfl⟩ := hL
  let f : Fin 3 → ↥A := ![⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩]
  have hf : Function.Injective f := by
    apply injective_three
    · intro h
      exact hxy (congrArg Subtype.val h)
    · intro h
      exact hzx (congrArg Subtype.val h).symm
    · intro h
      exact hzy (congrArg Subtype.val h).symm
  let S : Set Plane := {z, x, y}
  have hs : Collinear ℝ S := collinear_insert_of_mem_affineSpan_pair hzline
  have hmem : ∀ i, (f i).val ∈ S := by
    intro i
    fin_cases i <;> simp [f,S]
  have hl : line[ℝ, x, y] = affineSpan ℝ S :=
    hs.affineSpan_eq_of_ne (p₁ := x) (p₂ := y) (by simp [S]) (by simp [S]) hxy
  refine ⟨f, hf, ?_, ?_⟩
  · intro i
    rw [hl]
    exact subset_affineSpan ℝ S (hmem i)
  · intro i j hij
    rw [hl]
    apply hs.affineSpan_eq_of_ne (hmem i) (hmem j)
    exact fun h => hij (hf (Subtype.ext h))

open scoped Classical in
theorem tripartite_selection (A : Finset Plane) (hf : (Green69.tripleLines A).Finite)
    (average : ∀ x y z : ↥hf.toFinset → ↥A,
      (∀ l, x l ≠ y l ∧ x l ≠ z l ∧ y l ≠ z l) →
      ∃ c : ↥A → Fin 3, 2 * Fintype.card ↥hf.toFinset ≤
        9 * ((Finset.univ : Finset ↥hf.toFinset).filter fun l =>
          c (x l) ≠ c (y l) ∧ c (x l) ≠ c (z l) ∧ c (y l) ≠ c (z l)).card) :
    ∃ A₁ A₂ A₃ : Finset Plane, ∃ T : Finset (Plane × Plane × Plane),
      A₁ ⊆ A ∧ A₂ ⊆ A ∧ A₃ ⊆ A ∧
      Disjoint A₁ A₂ ∧ Disjoint A₁ A₃ ∧ Disjoint A₂ A₃ ∧
      T ⊆ A₁ ×ˢ (A₂ ×ˢ A₃) ∧
      2 * (Green69.tripleLines A).ncard ≤ 9 * T.card ∧
      (∀ t ∈ T, t.2.2 ∈ line[ℝ, t.1, t.2.1]) ∧
      (∀ a b c₁ c₂, (a,b,c₁) ∈ T → (a,b,c₂) ∈ T → c₁ = c₂) ∧
      (∀ a b₁ b₂ c, (a,b₁,c) ∈ T → (a,b₂,c) ∈ T → b₁ = b₂) ∧
      (∀ a₁ a₂ b c, (a₁,b,c) ∈ T → (a₂,b,c) ∈ T → a₁ = a₂) := by
  classical
  let I := ↥hf.toFinset
  choose f injf memf linef using fun l : I =>
    rich_line_representative A l.val (hf.mem_toFinset.mp l.property)
  obtain ⟨color, hcount⟩ := average (fun l => f l 0) (fun l => f l 1) (fun l => f l 2)
    (fun l => ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (injf l h),
      fun h => (by decide : (0 : Fin 3) ≠ 2) (injf l h),
      fun h => (by decide : (1 : Fin 3) ≠ 2) (injf l h)⟩)
  let good : Finset I := Finset.univ.filter fun l =>
    color (f l 0) ≠ color (f l 1) ∧ color (f l 0) ≠ color (f l 2) ∧ color (f l 1) ≠ color (f l 2)
  let J := ↥good
  have injColor (j : J) : Function.Injective (fun i => color (f j.val i)) := by
    obtain ⟨h01,h02,h12⟩ := (Finset.mem_filter.mp j.property).2
    exact injective_three h01 h02 h12
  let e (j : J) : Fin 3 ≃ Fin 3 :=
    Equiv.ofBijective (fun i => color (f j.val i)) ⟨injColor j, Finite.surjective_of_injective (injColor j)⟩
  let vertex (j : J) (i : Fin 3) : ↥A := f j.val ((e j).symm i)
  have hcolor (j : J) (i : Fin 3) : color (vertex j i) = i := (e j).apply_symm_apply i
  have hline (j : J) {i k : Fin 3} (hik : i ≠ k) :
      line[ℝ, (vertex j i).val, (vertex j k).val] = j.val.val :=
    linef j.val _ _ (fun h => hik ((e j).symm.injective h))
  have recover {j l : J} {i k : Fin 3} (hik : i ≠ k)
      (hi : (vertex j i).val = (vertex l i).val) (hk : (vertex j k).val = (vertex l k).val) : j = l := by
    apply Subtype.ext
    apply Subtype.ext
    calc
      j.val.val = line[ℝ, (vertex j i).val, (vertex j k).val] := (hline j hik).symm
      _ = line[ℝ, (vertex l i).val, (vertex l k).val] := by rw [hi,hk]
      _ = l.val.val := hline l hik
  let side (i : Fin 3) : Finset Plane := Finset.univ.image fun j : J => (vertex j i).val
  have vmem (j : J) (i : Fin 3) : (vertex j i).val ∈ side i :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have ssub (i : Fin 3) : side i ⊆ A := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact (vertex j i).property
  have sdis {i k : Fin 3} (hik : i ≠ k) : Disjoint (side i) (side k) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hq
    exact hik ((hcolor j i).symm.trans ((congrArg color (Subtype.ext (hj.trans hl.symm))).trans (hcolor l k)))
  let row (j : J) : Plane × Plane × Plane := ((vertex j 0).val, (vertex j 1).val, (vertex j 2).val)
  let T := (Finset.univ : Finset J).image row
  have eqrow {a b d : Plane} (ht : (a,b,d) ∈ T) :
      ∃ j : J, a = (vertex j 0).val ∧ b = (vertex j 1).val ∧ d = (vertex j 2).val := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht
    exact ⟨j, (congrArg Prod.fst hj).symm, (congrArg (fun p => p.2.1) hj).symm,
      (congrArg (fun p => p.2.2) hj).symm⟩
  have rowinj : Function.Injective row := by
    intro j l h
    exact recover (i := 0) (k := 1) (by decide) (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)
  have cardT : T.card = good.card := by
    rw [show T = Finset.univ.image row from rfl, Finset.card_image_of_injOn rowinj.injOn, Finset.card_univ]
    exact Fintype.card_coe _
  refine ⟨side 0, side 1, side 2, T, ssub 0, ssub 1, ssub 2, sdis (by decide), sdis (by decide),
    sdis (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b,d⟩ ht
    obtain ⟨j,rfl,rfl,rfl⟩ := eqrow ht
    exact Finset.mem_product.mpr ⟨vmem j 0, Finset.mem_product.mpr ⟨vmem j 1, vmem j 2⟩⟩
  · rw [cardT, Set.ncard_eq_toFinset_card _ hf]
    simpa only [Fintype.card_coe] using hcount
  · rintro ⟨a,b,d⟩ ht
    obtain ⟨j,rfl,rfl,rfl⟩ := eqrow ht
    rw [hline j (by decide : (0 : Fin 3) ≠ 1)]
    exact memf j.val _
  · intro a b d₁ d₂ h₁ h₂
    obtain ⟨i,ia,ib,id⟩ := eqrow h₁
    obtain ⟨j,ja,jb,jd⟩ := eqrow h₂
    obtain rfl := recover (i := 0) (k := 1) (by decide) (ia.symm.trans ja) (ib.symm.trans jb)
    exact id.trans jd.symm
  · intro a b₁ b₂ d h₁ h₂
    obtain ⟨i,ia,ib,id⟩ := eqrow h₁
    obtain ⟨j,ja,jb,jd⟩ := eqrow h₂
    obtain rfl := recover (i := 0) (k := 2) (by decide) (ia.symm.trans ja) (id.symm.trans jd)
    exact ib.trans jb.symm
  · intro a₁ a₂ b d h₁ h₂
    obtain ⟨i,ia,ib,id⟩ := eqrow h₁
    obtain ⟨j,ja,jb,jd⟩ := eqrow h₂
    obtain rfl := recover (i := 1) (k := 2) (by decide) (ib.symm.trans jb) (id.symm.trans jd)
    exact ia.trans ja.symm

end Green69Fleet
