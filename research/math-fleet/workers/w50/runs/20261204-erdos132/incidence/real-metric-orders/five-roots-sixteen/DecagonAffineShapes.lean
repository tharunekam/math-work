import DecagonObserverLaw
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace Erdos132.DecagonObserverLaw

def omit (m : Fin 5) (i : Fin 4) : Fin 5 :=
  ⟨if i.val < m.val then i.val else i.val+1, by split <;> omega⟩

private theorem increasing_four :
    ∀ f : Fin 4 → Fin 5, (∀ i j, i < j → f i < f j) →
      ∃ m : Fin 5, ∀ i, f i = omit m i := by decide +kernel

private theorem omit_strict : ∀ m : Fin 5, ∀ i j : Fin 4,
    i < j → omit m i < omit m j := by decide +kernel

def determinant (a b : ℝ) (m n : Fin 5) (k : Fin 4) : ℝ :=
  let X := fun i => cosine a b (omit m i)
  let Y := fun i => cosine a b (omit n i)
  (X k-X 0)*(Y 3-Y 0)-(Y k-Y 0)*(X 3-X 0)

private theorem distinct_four_shapes {a b g : ℝ} (F : Frame a b g) (m n : Fin 5)
    (ne : m ≠ n) : ∃ k : Fin 4, determinant a b m n k ≠ 0 := by
  have B := frame_bounds F
  have abLo := mul_le_mul B.al B.bl (by norm_num) F.a_nonneg
  have abHi := mul_le_mul B.au B.bu F.b_nonneg (by norm_num)
  fin_cases m <;> fin_cases n
  · exact (ne rfl).elim
  · refine ⟨1, ?_⟩
    change ((0:ℝ)-b)*((-a)-a)-((0:ℝ)-a)*((-a)-b) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨1, ?_⟩
    change ((0:ℝ)-b)*((-a)-a)-(b-a)*((-a)-b) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((-b)-b)*((-a)-a)-((0:ℝ)-a)*((-a)-b) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((-b)-b)*((-b)-a)-((0:ℝ)-a)*((-a)-b) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨1, ?_⟩
    change ((0:ℝ)-a)*((-a)-b)-((0:ℝ)-b)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · exact (ne rfl).elim
  · refine ⟨1, ?_⟩
    change ((0:ℝ)-a)*((-a)-a)-(b-a)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((-b)-a)*((-a)-a)-((0:ℝ)-a)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨1, ?_⟩
    change ((0:ℝ)-a)*((-b)-a)-(b-a)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨1, ?_⟩
    change (b-a)*((-a)-b)-((0:ℝ)-b)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨1, ?_⟩
    change (b-a)*((-a)-a)-((0:ℝ)-a)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · exact (ne rfl).elim
  · refine ⟨2, ?_⟩
    change ((-b)-a)*((-a)-a)-((0:ℝ)-a)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((-b)-a)*((-b)-a)-((0:ℝ)-a)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((0:ℝ)-a)*((-a)-b)-((-b)-b)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((0:ℝ)-a)*((-a)-a)-((-b)-a)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((0:ℝ)-a)*((-a)-a)-((-b)-a)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · exact (ne rfl).elim
  · refine ⟨2, ?_⟩
    change ((0:ℝ)-a)*((-b)-a)-((0:ℝ)-a)*((-a)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((0:ℝ)-a)*((-a)-b)-((-b)-b)*((-b)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨1, ?_⟩
    change (b-a)*((-a)-a)-((0:ℝ)-a)*((-b)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((0:ℝ)-a)*((-a)-a)-((-b)-a)*((-b)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · refine ⟨2, ?_⟩
    change ((0:ℝ)-a)*((-a)-a)-((0:ℝ)-a)*((-b)-a) ≠ 0
    intro bad
    nlinarith only [bad,F.a_sq,F.b_sq,B.gl,B.gu,abLo,abHi]
  · exact (ne rfl).elim

private theorem cosine_antitone {a b g : ℝ} (F : Frame a b g) :
    StrictAnti (cosine a b) := by
  have B := frame_bounds F
  intro i j h
  fin_cases i <;> fin_cases j
  · exact False.elim ((by decide : ¬ ((0:Fin 5) < 0)) h)
  · change b < a
    linarith only [B.al,B.au,B.bl,B.bu]
  · change (0:ℝ) < a
    linarith only [B.al,B.au,B.bl,B.bu]
  · change (-b) < a
    linarith only [B.al,B.au,B.bl,B.bu]
  · change (-a) < a
    linarith only [B.al,B.au,B.bl,B.bu]
  · exact False.elim ((by decide : ¬ ((1:Fin 5) < 0)) h)
  · exact False.elim ((by decide : ¬ ((1:Fin 5) < 1)) h)
  · change (0:ℝ) < b
    linarith only [B.al,B.au,B.bl,B.bu]
  · change (-b) < b
    linarith only [B.al,B.au,B.bl,B.bu]
  · change (-a) < b
    linarith only [B.al,B.au,B.bl,B.bu]
  · exact False.elim ((by decide : ¬ ((2:Fin 5) < 0)) h)
  · exact False.elim ((by decide : ¬ ((2:Fin 5) < 1)) h)
  · exact False.elim ((by decide : ¬ ((2:Fin 5) < 2)) h)
  · change (-b) < (0:ℝ)
    linarith only [B.al,B.au,B.bl,B.bu]
  · change (-a) < (0:ℝ)
    linarith only [B.al,B.au,B.bl,B.bu]
  · exact False.elim ((by decide : ¬ ((3:Fin 5) < 0)) h)
  · exact False.elim ((by decide : ¬ ((3:Fin 5) < 1)) h)
  · exact False.elim ((by decide : ¬ ((3:Fin 5) < 2)) h)
  · exact False.elim ((by decide : ¬ ((3:Fin 5) < 3)) h)
  · change (-a) < (-b)
    linarith only [B.al,B.au,B.bl,B.bu]
  · exact False.elim ((by decide : ¬ ((4:Fin 5) < 0)) h)
  · exact False.elim ((by decide : ¬ ((4:Fin 5) < 1)) h)
  · exact False.elim ((by decide : ¬ ((4:Fin 5) < 2)) h)
  · exact False.elim ((by decide : ¬ ((4:Fin 5) < 3)) h)
  · exact False.elim ((by decide : ¬ ((4:Fin 5) < 4)) h)


private theorem spoke_increasing {a b g r : ℝ} (F : Frame a b g) (hr : 0 < r) :
    StrictMono (fun i => spoke (cosine a b i) r) := by
  intro i j hij
  have h := mul_pos hr (sub_pos.mpr (cosine_antitone F hij))
  unfold spoke
  nlinarith only [h]

noncomputable def palette (a b r : ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun i : Fin 5 => spoke (cosine a b i) r)

private theorem four_coincidences {a b g r s : ℝ} (F : Frame a b g) (hr : 0 < r)
    (m n : Fin 5) (matches : ∀ k : Fin 4,
      spoke (cosine a b (omit m k)) r = spoke (cosine a b (omit n k)) s) :
    r = s := by
  let X := fun k : Fin 4 => cosine a b (omit m k)
  let Y := fun k : Fin 4 => cosine a b (omit n k)
  have diff (k : Fin 4) : r*(X k-X 0) = s*(Y k-Y 0) := by
    have hk := matches k
    have hz := matches 0
    change 1+r*r-2*r*X k = 1+s*s-2*s*Y k at hk
    change 1+r*r-2*r*X 0 = 1+s*s-2*s*Y 0 at hz
    nlinarith only [hk,hz]
  by_cases eq : m=n
  · subst n
    have last := diff 3
    change r*(X 3-X 0)=s*(X 3-X 0) at last
    have strict : X 3 < X 0 := cosine_antitone F (omit_strict m 0 3 (by decide))
    have product : (r-s)*(X 3-X 0)=0 := by nlinarith only [last]
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr strict.ne))
  · obtain ⟨k,hk⟩ := distinct_four_shapes F m n eq
    apply False.elim
    apply hk
    change (X k-X 0)*(Y 3-Y 0)-(Y k-Y 0)*(X 3-X 0)=0
    have product : r*((X k-X 0)*(Y 3-Y 0)-(Y k-Y 0)*(X 3-X 0))=0 := by
      calc
        _ = (r*(X k-X 0))*(Y 3-Y 0) - (r*(X 3-X 0))*(Y k-Y 0) := by ring
        _ = 0 := by rw [diff k,diff 3]; ring
    exact (mul_eq_zero.mp product).resolve_left hr.ne'

theorem palette_card {a b g r : ℝ} (F : Frame a b g) (hr : 0 < r) :
    (palette a b r).card = 5 := by
  classical
  unfold palette
  rw [Finset.card_image_of_injective _ (spoke_increasing F hr).injective]
  decide

theorem overlap_le_three {a b g r s : ℝ} (F : Frame a b g)
    (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    ((palette a b r) ∩ (palette a b s)).card ≤ 3 := by
  classical
  by_contra! excessive
  obtain ⟨T,hT,hsize⟩ := Finset.exists_subset_card_eq (show 4 ≤ ((palette a b r) ∩
    (palette a b s)).card by omega)
  let e := T.orderEmbOfFin hsize
  have member (k : Fin 4) := Finset.mem_inter.mp (hT (T.orderEmbOfFin_mem hsize k))
  have left (k : Fin 4) : ∃ i : Fin 5, spoke (cosine a b i) r = e k := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (member k).1
    exact ⟨i,hi⟩
  have right (k : Fin 4) : ∃ i : Fin 5, spoke (cosine a b i) s = e k := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (member k).2
    exact ⟨i,hi⟩
  choose I hi using left
  choose J hj using right
  have monoI (i j : Fin 4) (h : i<j) : I i < I j := by
    apply (spoke_increasing F hr).lt_iff_lt.mp
    rw [hi i,hi j]
    exact e.strictMono h
  have monoJ (i j : Fin 4) (h : i<j) : J i < J j := by
    apply (spoke_increasing F hs).lt_iff_lt.mp
    rw [hj i,hj j]
    exact e.strictMono h
  obtain ⟨m,hm⟩ := increasing_four I monoI
  obtain ⟨n,hn⟩ := increasing_four J monoJ
  apply hne
  apply four_coincidences F hr m n
  intro k
  rw [←hm k,←hn k,hi k,hj k]

end Erdos132.DecagonObserverLaw

#print axioms Erdos132.DecagonObserverLaw.palette_card
#print axioms Erdos132.DecagonObserverLaw.overlap_le_three
