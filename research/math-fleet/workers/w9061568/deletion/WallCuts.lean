import UpstreamMelchiorR22H1

/-! Wall chambers and vertex crossings for the affine arrangement used in
the accepted R22.H1 proof. The comparison receipt identifies that source. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.WallCuts
open OMA.P_Erdos101_erdos_101_R22_H1
noncomputable section
open scoped Classical Finset

def positiveOthers (A : Finset Line) (l : Line) (x : ℝ × ℝ) : Finset Line :=
  (A.erase l).filter (fun h => 0 < evalL h x)

def pattern (A : Finset Line) (l : Line) (x : ℝ × ℝ) (side : Bool) : Finset Line :=
  if side then insert l (positiveOthers A l x) else positiveOthers A l x

theorem mem_other {A : Finset Line} {l h : Line} (hh : h ∈ A.erase l)
    (x : ℝ × ℝ) (side : Bool) : h ∈ pattern A l x side ↔ 0 < evalL h x := by
  have hne := Finset.ne_of_mem_erase hh
  cases side <;> simp [pattern,positiveOthers,hh,hne]

theorem flip_pattern (A : Finset Line) (l : Line) (x : ℝ × ℝ) (side : Bool) :
    flipC (pattern A l x side) l = pattern A l x (!side) := by
  have hn : l ∉ positiveOthers A l x := by simp [positiveOthers]
  cases side <;> simp [pattern,flipC,hn]

/-- Both choices of side at any nonvertex point of the supporting line
are actual chambers, witnessed by a sufficiently short normal displacement. -/
theorem realized {A : Finset Line} {l : Line} (hl : l ∈ A)
    (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (x : ℝ × ℝ) (onLine : evalL l x = 0)
    (regular : ∀ h ∈ A.erase l, evalL h x ≠ 0) (side : Bool) :
    pattern A l x side ∈ chambers A := by
  let C := pattern A l x side
  let q := sgnC C l
  let v : ℝ × ℝ := (q*l.1,q*l.2.1)
  have sub : C ⊆ A := by
    have base : positiveOthers A l x ⊆ A :=
      (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    cases side
    · exact base
    · exact Finset.insert_subset hl base
  have square : q*q = 1 := by
    by_cases hc : l ∈ C <;> simp [q,sgnC,hc]
  have normal : 0 < q * evalLin l v := by
    have hnorm := norm_sq_pos hn
    calc
      0 < l.1^2+l.2.1^2 := hnorm
      _ = q * evalLin l v := by
        change _ = q * (l.1*(q*l.1)+l.2.1*(q*l.2.1))
        calc
          _ = (q*q)*(l.1^2+l.2.1^2) := by rw [square,one_mul]
          _ = _ := by ring
  have off (h : Line) (hh : h ∈ A.erase l) : 0 < sgnC C h * evalL h x := by
    by_cases hp : 0 < evalL h x
    · have hm : h ∈ C := (mem_other hh x side).2 hp
      simpa [sgnC_mem hm] using hp
    · have hm : h ∉ C := fun hm => hp ((mem_other hh x side).1 hm)
      rw [sgnC_notMem hm]
      rw [neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) (regular h hh))
  obtain ⟨e,he,perturb⟩ := exists_pos_perturb (A.erase l)
    (fun h => sgnC C h * evalL h x) (fun h => sgnC C h * evalLin h v) off
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,
    (x.1+e*v.1,x.2+e*v.2),?_⟩
  intro h hh
  rw [evalL_add_smul]
  by_cases eq : h=l
  · subst h
    change 0 < q * (evalL l x + e*evalLin l v)
    rw [onLine,zero_add]
    nlinarith [mul_pos he normal]
  · have hp := perturb h (Finset.mem_erase.mpr ⟨eq,hh⟩)
    change 0 < sgnC C h * (evalL h x + e*evalLin h v)
    linarith only [hp]

theorem is_wall {A : Finset Line} {l : Line} (hl : l ∈ A)
    (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (x : ℝ × ℝ) (onLine : evalL l x=0)
    (regular : ∀ h ∈ A.erase l, evalL h x ≠ 0) (side : Bool) :
    l ∈ walls A (pattern A l x side) := by
  apply Finset.mem_filter.mpr
  exact ⟨hl, by rw [flip_pattern]; exact realized hl hn x onLine regular (!side)⟩

/-- Between two regular parameters the label of a different line changes
exactly when its intersection with the support is crossed. -/
theorem crosses_iff {A : Finset Line} {l h : Line} (hh : h ∈ A.erase l)
    (hc : crossL l h ≠ 0) {a b : ℝ} (hab : a < b)
    (ha : a ≠ interParam l h) (hb : b ≠ interParam l h) (side : Bool) :
    (h ∈ pattern A l (linePt l a) side ↔ h ∉ pattern A l (linePt l b) side) ↔
      a < interParam l h ∧ interParam l h < b := by
  simp only [mem_other hh, evalL_linePt_eq_mul_sub hc, mul_pos_iff]
  rcases lt_or_gt_of_ne hc with hneg | hpos <;> grind

/-- At one vertex all and only the other incident line labels change. -/
theorem changes_at_vertex {A : Finset Line} {l : Line} {a b v : ℝ}
    (hab : a < b)
    (transverse : ∀ h ∈ A.erase l, crossL l h ≠ 0)
    (regular : ∀ h ∈ A.erase l, a ≠ interParam l h ∧ b ≠ interParam l h)
    (onlyVertex : ∀ h ∈ A.erase l,
      (a < interParam l h ∧ interParam l h < b) ↔ interParam l h = v)
    (side : Bool) (h : Line) (hh : h ∈ A.erase l) :
    (h ∈ pattern A l (linePt l a) side ↔ h ∉ pattern A l (linePt l b) side) ↔
      evalL h (linePt l v) = 0 := by
  rw [crosses_iff hh (transverse h hh) hab (regular h hh).1 (regular h hh).2,
    onlyVertex h hh, evalL_linePt_eq_mul_sub (transverse h hh)]
  simp only [mul_eq_zero,transverse h hh,or_false,sub_eq_zero]
  exact eq_comm


/-- A direction at a vertex assigns signs by value on nonincident lines
and by the directional linear part on incident lines. -/
def sectorPattern (A : Finset Line) (x v : ℝ × ℝ) : Finset Line :=
  A.filter (fun h => 0 < evalL h x ∨ (evalL h x = 0 ∧ 0 < evalLin h v))

def regularDirection (A : Finset Line) (x v : ℝ × ℝ) : Prop :=
  ∀ h ∈ A, evalL h x = 0 → evalLin h v ≠ 0

private theorem signed_positive {C : Finset Line} {h : Line} {z : ℝ}
    (nonzero : z ≠ 0) (spec : h ∈ C ↔ 0 < z) : 0 < sgnC C h * z := by
  by_cases mem : h ∈ C
  · simpa [sgnC,mem] using spec.mp mem
  · have neg : z < 0 := lt_of_le_of_ne (le_of_not_gt (fun hp => mem (spec.mpr hp))) nonzero
    simpa [sgnC,mem] using neg

theorem sector_realized {A : Finset Line} {x v : ℝ × ℝ}
    (reg : regularDirection A x v) : sectorPattern A x v ∈ chambers A := by
  let C := sectorPattern A x v
  let I := A.filter (fun h => evalL h x ≠ 0)
  have off (h : Line) (hh : h ∈ I) : 0 < sgnC C h * evalL h x := by
    obtain ⟨mem,hn⟩ := Finset.mem_filter.mp hh
    apply signed_positive hn
    simp [C,sectorPattern,mem,hn]
  obtain ⟨e,he,perturb⟩ := exists_pos_perturb I (fun h => sgnC C h * evalL h x)
    (fun h => sgnC C h * evalLin h v) off
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
    (x.1+e*v.1,x.2+e*v.2),?_⟩
  intro h hh
  change 0 < sgnC C h * evalL h (x.1+e*v.1,x.2+e*v.2)
  rw [evalL_add_smul]
  by_cases active : evalL h x=0
  · have hd : 0 < sgnC C h * evalLin h v := by
      apply signed_positive (reg h hh active)
      simp [C,sectorPattern,hh,active]
    rw [active,zero_add]
    nlinarith [mul_pos he hd]
  · have hp := perturb h (Finset.mem_filter.mpr ⟨hh,active⟩)
    linarith only [hp]

/-- For a realized chamber, the weak inequalities at x are equivalent
to the sign pattern of an actual regular direction from x. -/
theorem weak_iff_sector {A C : Finset Line} {x : ℝ × ℝ} (hc : C ∈ chambers A) :
    (∀ h ∈ A, 0 ≤ sgnC C h * evalL h x) ↔
      ∃ v, regularDirection A x v ∧ C = sectorPattern A x v := by
  obtain ⟨sub,y,hy⟩ := Finset.mem_filter.mp hc
  have subset := Finset.mem_powerset.mp sub
  constructor
  · intro weak
    let v : ℝ × ℝ := (y.1-x.1,y.2-x.2)
    have difference (h : Line) : evalLin h v = evalL h y - evalL h x := by
      simp only [evalLin,evalL,v]
      ring
    have nonzero (h : Line) (hh : h ∈ A) : evalL h y ≠ 0 := by
      intro hz
      have hpos := hy h hh
      rw [hz,mul_zero] at hpos
      exact (lt_irrefl _ hpos)
    have reg : regularDirection A x v := by
      intro h hh hz
      simpa [difference,hz] using nonzero h hh
    refine ⟨v,reg,?_⟩
    ext h
    by_cases mem : h ∈ A
    · have hweak := weak h mem
      have hstrict := hy h mem
      simp only [sectorPattern,Finset.mem_filter,mem,true_and,difference]
      by_cases hp : h ∈ C
      · rw [sgnC_mem hp,one_mul] at hweak hstrict
        constructor
        · intro _
          rcases lt_or_eq_of_le hweak with pos | zero
          · exact Or.inl pos
          · exact Or.inr ⟨zero.symm,by linarith⟩
        · exact fun _ => hp
      · rw [sgnC_notMem hp,neg_one_mul] at hweak hstrict
        constructor
        · exact fun hmem => (hp hmem).elim
        · rintro (pos | ⟨zero,pos⟩) <;> exfalso <;> linarith
    · have out : h ∉ C := fun hm => mem (subset hm)
      simp [sectorPattern,mem,out]
  · rintro ⟨v,_,rfl⟩ h hh
    by_cases hz : evalL h x = 0
    · simp [hz]
    · exact le_of_lt (signed_positive hz (by simp [sectorPattern,hh,hz]))

/-- Opposite directions reverse precisely the labels of incident lines. -/
theorem antipodal_flip {A : Finset Line} {x v : ℝ × ℝ} (reg : regularDirection A x v)
    (h : Line) (hh : h ∈ A) :
    (h ∈ sectorPattern A x v ↔ h ∉ sectorPattern A x (-v.1,-v.2)) ↔ evalL h x = 0 := by
  have opposite : evalLin h (-v.1,-v.2) = -evalLin h v := by
    simp only [evalLin]
    ring
  by_cases hz : evalL h x=0
  · have hn := reg h hh hz
    simp only [sectorPattern,Finset.mem_filter,hh,true_and,hz,lt_irrefl,false_or,opposite]
    rcases lt_or_gt_of_ne hn with neg | pos <;> grind
  · simp [sectorPattern,hh,hz]
    grind


/-- The closure of a nonempty chamber consists exactly of its weak
half-plane inequalities, including vertices with several incident lines. -/
theorem closure_iff_weak {A C : Finset Line} {x : ℝ × ℝ} (hc : C ∈ chambers A) :
    x ∈ closure {p | inReg A C p} ↔ ∀ h ∈ A, 0 ≤ sgnC C h * evalL h x := by
  constructor
  · intro hx h hh
    have closed : IsClosed {p : ℝ × ℝ | 0 ≤ sgnC C h * evalL h p} := by
      apply isClosed_le continuous_const
      unfold evalL
      fun_prop
    exact (closure_minimal (fun p hp => (hp h hh).le) closed) hx
  · intro weak
    obtain ⟨_,y,hy⟩ := Finset.mem_filter.mp hc
    let f : ℝ → ℝ × ℝ := fun t => ((1-t)*x.1+t*y.1,(1-t)*x.2+t*y.2)
    have cont : Continuous f := by dsimp [f]; fun_prop
    have subset : Set.Ioc (0:ℝ) 1 ⊆ f ⁻¹' closure {p | inReg A C p} := by
      intro t ht
      apply subset_closure
      intro h hh
      have mix : sgnC C h * evalL h (f t) =
          (1-t)*(sgnC C h * evalL h x)+t*(sgnC C h * evalL h y) := by
        dsimp [f,evalL]
        ring
      rw [mix]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (weak h hh))
        (mul_pos ht.1 (hy h hh))
    have hzero : (0:ℝ) ∈ closure (Set.Ioc (0:ℝ) 1) := by
      rw [closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]
      exact ⟨le_rfl,zero_le_one⟩
    have atZero := (closure_minimal subset (isClosed_closure.preimage cont)) hzero
    change f 0 ∈ closure {p | inReg A C p} at atZero
    simpa [f] using atZero

/-- Every chamber at a vertex, in the usual topological sense, comes from
a regular direction of the incident line pencil. -/
theorem closure_iff_sector {A C : Finset Line} {x : ℝ × ℝ} (hc : C ∈ chambers A) :
    x ∈ closure {p | inReg A C p} ↔
      ∃ v, regularDirection A x v ∧ C = sectorPattern A x v :=
  (closure_iff_weak hc).trans (weak_iff_sector hc)


def incident (A : Finset Line) (x : ℝ × ℝ) : Finset Line :=
  A.filter (fun h => evalL h x = 0)

def fixedPositive (A : Finset Line) (x : ℝ × ℝ) : Finset Line :=
  A.filter (fun h => 0 < evalL h x)

def conePattern (I : Finset Line) (v : ℝ × ℝ) : Finset Line :=
  I.filter (fun h => 0 < evalLin h v)

private theorem cone_iff {I B : Finset Line} :
    B ∈ asymp I ↔ ∃ v, (∀ h ∈ I, evalLin h v ≠ 0) ∧ B=conePattern I v := by
  constructor
  · intro hb
    obtain ⟨sub,v,hv⟩ := Finset.mem_filter.mp hb
    refine ⟨v,?_,?_⟩
    · intro h hh hz
      have pos := hv h hh
      rw [hz,mul_zero] at pos
      exact lt_irrefl _ pos
    · ext h
      by_cases hh : h ∈ I
      · have pos := hv h hh
        by_cases hm : h ∈ B
        · rw [sgnC_mem hm,one_mul] at pos
          simp [conePattern,hh,hm,pos]
        · rw [sgnC_notMem hm,neg_one_mul] at pos
          have hn : ¬ 0 < evalLin h v := by linarith
          simp [conePattern,hh,hm,hn]
      · have out : h ∉ B := fun hB => hh (Finset.mem_powerset.mp sub hB)
        simp [conePattern,hh,out]
  · rintro ⟨v,reg,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),v,?_⟩
    intro h hh
    exact signed_positive (reg h hh) (by simp [conePattern,hh])

theorem split_sector (A : Finset Line) (x v : ℝ × ℝ) :
    sectorPattern A x v = conePattern (incident A x) v ∪ fixedPositive A x := by
  ext h
  simp only [sectorPattern,conePattern,incident,fixedPositive,Finset.mem_filter,Finset.mem_union]
  tauto

/-- Restricting to the lines through x gives all local directions; the
strict signs of all other lines are fixed throughout the local chambers. -/
theorem incident_chambers (A : Finset Line) (x : ℝ × ℝ) :
    (chambers A).filter (fun C => x ∈ closure {p | inReg A C p}) =
      (asymp (incident A x)).image (fun B => B ∪ fixedPositive A x) := by
  ext C
  constructor
  · intro h
    obtain ⟨hc,hx⟩ := Finset.mem_filter.mp h
    obtain ⟨v,reg,rfl⟩ := (closure_iff_sector hc).mp hx
    refine Finset.mem_image.mpr ⟨conePattern (incident A x) v, cone_iff.mpr ⟨v,?_,rfl⟩,
      (split_sector A x v).symm⟩
    intro h hh
    obtain ⟨hm,zero⟩ := Finset.mem_filter.mp hh
    exact reg h hm zero
  · intro h
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨v,nonzero,rfl⟩ := cone_iff.mp hB
    have reg : regularDirection A x v := by
      intro h hm zero
      exact nonzero h (Finset.mem_filter.mpr ⟨hm,zero⟩)
    rw [← split_sector]
    have hc := sector_realized reg
    exact Finset.mem_filter.mpr ⟨hc,(closure_iff_sector hc).mpr ⟨v,reg,rfl⟩⟩

/-- A point on k≥1 lines is in the topological closures of exactly 2k
chambers in the sibling's actual real affine arrangement. -/
theorem incident_chamber_count {A : Finset Line} {x : ℝ × ℝ}
    (hne : (incident A x).Nonempty)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ h ∈ A, l ≠ h → crossL l h ≠ 0) :
    ((chambers A).filter (fun C => x ∈ closure {p | inReg A C p})).card = 2*mult A x := by
  rw [incident_chambers]
  change _ = 2*(incident A x).card
  have inj : Set.InjOn (fun B : Finset Line => B ∪ fixedPositive A x)
      (asymp (incident A x) : Set (Finset Line)) := by
    intro B hB D hD eq
    have bs := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    have ds := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    ext h
    by_cases hi : h ∈ incident A x
    · have hz := (Finset.mem_filter.mp hi).2
      have out : h ∉ fixedPositive A x := by simp [fixedPositive,hz]
      have he := Finset.ext_iff.mp eq h
      simpa only [Finset.mem_union,out,or_false] using he
    · have hb : h ∉ B := fun hm => hi (bs hm)
      have hd : h ∉ D := fun hm => hi (ds hm)
      simp [hb,hd]
  rw [Finset.card_image_of_injOn inj]
  exact card_asymp_eq _ hne (fun l hl => hnz l (Finset.mem_filter.mp hl).1)
    (fun l hl h hh => hnp l (Finset.mem_filter.mp hl).1 h (Finset.mem_filter.mp hh).1)


/-- A central affine arrangement has exactly the strict sign patterns of
its linear directions. Translation by the common point gives the witness. -/
theorem central_chambers {I : Finset Line} {x : ℝ × ℝ}
    (central : ∀ h ∈ I, evalL h x=0) : chambers I = asymp I := by
  apply Finset.Subset.antisymm _ (asymp_subset_chambers I)
  intro C hc
  obtain ⟨sub,y,hy⟩ := Finset.mem_filter.mp hc
  refine Finset.mem_filter.mpr ⟨sub,(y.1-x.1,y.2-x.2),?_⟩
  intro h hh
  have difference : evalLin h (y.1-x.1,y.2-x.2)=evalL h y := by
    calc
      _ = evalL h y-evalL h x := by dsimp [evalLin,evalL]; ring
      _ = _ := by rw [central h hh,sub_zero]
  rw [difference]
  exact hy h hh

theorem central_vertices {I : Finset Line} {x : ℝ × ℝ}
    (central : ∀ h ∈ I, evalL h x=0) (size : 2 ≤ I.card)
    (hnp : ∀ l ∈ I, ∀ h ∈ I, l ≠ h → crossL l h ≠ 0) :
    verts I = {x} := by
  have meet (a : Line) (ha : a ∈ I) (b : Line) (hb : b ∈ I) (ne : a≠b) :
      interL a b=x :=
    (eq_interL_of_evalL_zero (hnp a ha b hb ne) (central a ha) (central b hb)).symm
  ext p
  simp only [verts,Finset.mem_image,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a,b⟩,hab,rfl⟩
    obtain ⟨ha,hb,ne⟩ := Finset.mem_offDiag.mp hab
    exact meet a ha b hb ne
  · rintro rfl
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (by omega : 1<I.card)
    exact ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩,meet a ha b hb ne⟩

/-- Every sector of a real pencil of at least two lines has precisely two
walls. The total wall count and the lower bound for individual sectors
both come from the accepted upstream affine arrangement proof. -/
theorem pencil_two_walls {I C : Finset Line} {x : ℝ × ℝ}
    (central : ∀ h ∈ I, evalL h x=0) (size : 2 ≤ I.card)
    (hnz : ∀ l ∈ I, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ I, ∀ h ∈ I, l ≠ h → crossL l h ≠ 0)
    (hc : C ∈ chambers I) : (walls I C).card=2 := by
  have eq := central_chambers central
  have lower (B : Finset Line) (hb : B ∈ chambers I) : 2 ≤ (walls I B).card :=
    two_le_walls_of_asymp I B hnz hnp size (eq ▸ hb)
  have card : (chambers I).card=2*I.card := by
    rw [eq]
    exact card_asymp_eq I (Finset.card_pos.mp (by omega)) hnz hnp
  have multi : mult I x=I.card := by
    unfold mult
    rw [Finset.filter_true_of_mem central]
  have total := sum_walls_eq I hnz hnp
  rw [central_vertices central size hnp,Finset.sum_singleton,multi] at total
  have atLeast := lower C hc
  by_contra neq
  have strict : (∑ _B ∈ chambers I, (2:ℕ)) < ∑ B ∈ chambers I, (walls I B).card :=
    Finset.sum_lt_sum lower ⟨C,hc,by omega⟩
  simp only [Finset.sum_const,smul_eq_mul,card] at strict
  omega


private theorem flip_union {B P : Finset Line} {h : Line} (out : h ∉ P) :
    flipC (B ∪ P) h = flipC B h ∪ P := by
  ext j
  by_cases eq : j=h
  · subst j
    by_cases hb : h ∈ B <;> simp [flipC,hb,out]
  · by_cases hb : h ∈ B <;> simp [flipC,hb,out,eq]

private theorem lift_iff {A B : Finset Line} {x : ℝ × ℝ} (sub : B ⊆ incident A x) :
    B ∪ fixedPositive A x ∈ (chambers A).filter (fun C => x ∈ closure {p | inReg A C p}) ↔
      B ∈ asymp (incident A x) := by
  rw [incident_chambers]
  constructor
  · intro h
    obtain ⟨D,hD,eq⟩ := Finset.mem_image.mp h
    have ds := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    have same : D=B := by
      ext j
      by_cases hi : j ∈ incident A x
      · have zero := (Finset.mem_filter.mp hi).2
        have out : j ∉ fixedPositive A x := by simp [fixedPositive,zero]
        have he := Finset.ext_iff.mp eq j
        simpa only [Finset.mem_union,out,or_false] using he
      · have hd : j ∉ D := fun hm => hi (ds hm)
        have hb : j ∉ B := fun hm => hi (sub hm)
        simp [hd,hb]
    exact same ▸ hD
  · intro hb
    exact Finset.mem_image.mpr ⟨B,hb,rfl⟩

/-- For every incident chamber, keeping its walls through x gives exactly
the walls of its local pencil sector. This transfers local adjacency to
the sibling's original wall relation. -/
theorem local_walls {A B : Finset Line} {x : ℝ × ℝ} (hb : B ∈ asymp (incident A x)) :
    (walls A (B ∪ fixedPositive A x)).filter (fun h => evalL h x=0) =
      walls (incident A x) B := by
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
  have mem := Finset.mem_filter.mp ((lift_iff sub).mpr hb)
  have weak := (closure_iff_weak mem.1).mp mem.2
  have central (j : Line) (hj : j ∈ incident A x) := (Finset.mem_filter.mp hj).2
  ext h
  by_cases hi : h ∈ incident A x
  · obtain ⟨hm,zero⟩ := Finset.mem_filter.mp hi
    have out : h ∉ fixedPositive A x := by simp [fixedPositive,zero]
    have membership : flipC (B ∪ fixedPositive A x) h ∈ chambers A ↔
        flipC B h ∈ chambers (incident A x) := by
      rw [central_chambers central,← lift_iff (flipC_subset sub hi),← flip_union out]
      constructor
      · intro ch
        apply Finset.mem_filter.mpr
        refine ⟨ch,(closure_iff_weak ch).mpr ?_⟩
        intro j hj
        by_cases e : j=h
        · subst j
          simp [zero]
        · rw [sgnC_flipC_eq e]
          exact weak j hj
      · intro ch
        exact (Finset.mem_filter.mp ch).1
    simp only [walls,Finset.mem_filter,hm,hi,zero,true_and,and_true,membership]
  · constructor
    · intro hh
      obtain ⟨hw,hz⟩ := Finset.mem_filter.mp hh
      exact (hi (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hz⟩)).elim
    · intro hh
      exact (hi (Finset.mem_filter.mp hh).1).elim

/-- A chamber touching a point of multiplicity at least two has exactly
two actual walls containing that point. -/
theorem two_incident_walls {A C : Finset Line} {x : ℝ × ℝ} (hc : C ∈ chambers A)
    (hx : x ∈ closure {p | inReg A C p}) (size : 2 ≤ mult A x)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ h ∈ A, l ≠ h → crossL l h ≠ 0) :
    ((walls A C).filter (fun h => evalL h x=0)).card = 2 := by
  have mem : C ∈ (chambers A).filter (fun D => x ∈ closure {p | inReg A D p}) :=
    Finset.mem_filter.mpr ⟨hc,hx⟩
  rw [incident_chambers] at mem
  obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp mem
  rw [local_walls hb]
  have central (l : Line) (hl : l ∈ incident A x) := (Finset.mem_filter.mp hl).2
  apply pencil_two_walls central size
  · exact fun l hl => hnz l (Finset.mem_filter.mp hl).1
  · exact fun l hl h hh => hnp l (Finset.mem_filter.mp hl).1 h (Finset.mem_filter.mp hh).1
  · rwa [central_chambers central]


def disagreements (A C D : Finset Line) : Finset Line :=
  A.filter (fun h => sgnC C h ≠ sgnC D h)

private theorem improving_wall {A C D : Finset Line}
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ h ∈ A, l ≠ h → crossL l h ≠ 0)
    (hc : C ∈ chambers A) (hd : D ∈ chambers A) (ne : C≠D) :
    ∃ h ∈ walls A C, sgnC C h ≠ sgnC D h := by
  by_contra! same
  obtain ⟨ds,y,dy⟩ := Finset.mem_filter.mp hd
  have cy := inReg_of_walls A C hnz hnp hc y (fun h hw => by
    rw [same h hw]
    exact dy h (Finset.mem_filter.mp hw).1)
  apply ne
  ext h
  by_cases ha : h ∈ A
  · have cp := cy h ha
    have dp := dy h ha
    by_cases cm : h ∈ C <;> by_cases dm : h ∈ D <;>
      simp [sgnC,cm,dm] at cp dp ⊢ <;> linarith
  · have cm : h ∉ C := fun hm => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1 hm)
    have dm : h ∉ D := fun hm => ha (Finset.mem_powerset.mp ds hm)
    simp [cm,dm]

private theorem erase_disagreement {A C D : Finset Line} {h : Line}
    (diff : sgnC C h ≠ sgnC D h) :
    disagreements A (flipC C h) D = (disagreements A C D).erase h := by
  ext j
  by_cases same : j=h
  · subst j
    have agree : sgnC (flipC C h) h = sgnC D h := by
      rw [sgnC_flipC_self]
      by_cases cm : h ∈ C <;> by_cases dm : h ∈ D <;> simp_all [sgnC]
    simp only [disagreements,Finset.mem_filter,Finset.mem_erase]
    simp [agree]
  · simp [disagreements,same,sgnC_flipC_eq same]

/-- A walk crosses actual walls through x. Its index records its length. -/
inductive WallWalk (A : Finset Line) (x : ℝ × ℝ) : Finset Line → Finset Line → ℕ → Prop
  | refl (C : Finset Line) : WallWalk A x C C 0
  | step {C D : Finset Line} {h : Line} {n : ℕ} (wall : h ∈ walls A C)
      (through : evalL h x=0) (rest : WallWalk A x (flipC C h) D n) :
      WallWalk A x C D (n+1)

/-- Any two incident chambers are connected by crossing walls through x.
The number of crossings equals the number of different line signs. -/
theorem incident_wall_walk {A C D : Finset Line} {x : ℝ × ℝ}
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ h ∈ A, l ≠ h → crossL l h ≠ 0)
    (hc : C ∈ chambers A) (hd : D ∈ chambers A)
    (cx : x ∈ closure {p | inReg A C p}) (dx : x ∈ closure {p | inReg A D p}) :
    WallWalk A x C D (disagreements A C D).card := by
  by_cases same : C=D
  · subst D
    simpa [disagreements] using WallWalk.refl (A:=A) (x:=x) C
  · obtain ⟨h,wall,diff⟩ := improving_wall hnz hnp hc hd same
    obtain ⟨ha,next⟩ := Finset.mem_filter.mp wall
    have weak := (closure_iff_weak hc).mp cx
    have zero : evalL h x=0 := by
      have cp := weak h ha
      have dp := (closure_iff_weak hd).mp dx h ha
      by_cases cm : h ∈ C <;> by_cases dm : h ∈ D <;>
        simp [sgnC,cm,dm] at cp dp diff <;> linarith
    have nextX : x ∈ closure {p | inReg A (flipC C h) p} := by
      apply (closure_iff_weak next).mpr
      intro j hj
      by_cases eq : j=h
      · subst j
        simp [zero]
      · rw [sgnC_flipC_eq eq]
        exact weak j hj
    have bad : h ∈ disagreements A C D := Finset.mem_filter.mpr ⟨ha,diff⟩
    have remaining : (disagreements A (flipC C h) D).card+1=(disagreements A C D).card := by
      rw [erase_disagreement diff,Finset.card_erase_of_mem bad]
      have pos := Finset.card_pos.mpr ⟨h,bad⟩
      omega
    have tail := incident_wall_walk hnz hnp next hd nextX dx
    have path := WallWalk.step wall zero tail
    rwa [remaining] at path
termination_by (disagreements A C D).card
decreasing_by omega


/-- Crossing one wall can change at most its one line label. -/
theorem wall_walk_lower_bound {A C D : Finset Line} {x : ℝ × ℝ} {n : ℕ}
    (walk : WallWalk A x C D n) : (disagreements A C D).card ≤ n := by
  induction walk with
  | refl C => simp [disagreements]
  | @step C D h n wall through rest ih =>
    have sub : disagreements A C D ⊆ insert h (disagreements A (flipC C h) D) := by
      intro j hj
      obtain ⟨ha,diff⟩ := Finset.mem_filter.mp hj
      by_cases eq : j=h
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_filter.mpr ⟨ha,by rwa [sgnC_flipC_eq eq]⟩
    have upper := Finset.card_le_card sub
    have single := Finset.card_insert_le h (disagreements A (flipC C h) D)
    omega

private theorem sign_diff (C D : Finset Line) (h : Line) :
    (sgnC C h≠sgnC D h) ↔ (h∈C ↔ h∉D) := by
  by_cases cm : h∈C <;> by_cases dm : h∈D <;> norm_num [sgnC,cm,dm]

/-- The labels on which opposite directions differ are exactly the lines
of the arrangement passing through x. -/
theorem antipodal_disagreements {A : Finset Line} {x v : ℝ × ℝ}
    (reg : regularDirection A x v) :
    disagreements A (sectorPattern A x v) (sectorPattern A x (-v.1,-v.2))=incident A x := by
  ext h
  by_cases ha : h ∈ A
  · simp only [disagreements,incident,Finset.mem_filter,ha,true_and,sign_diff]
    exact antipodal_flip reg h ha
  · simp [disagreements,incident,ha]

/-- The graph distance between antipodal sectors equals the multiplicity
of x. In particular the opposite sector at a quadruple vertex is four
actual wall crossings away. -/
theorem antipodal_wall_distance {A : Finset Line} {x v : ℝ × ℝ}
    (reg : regularDirection A x v)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ h ∈ A, l ≠ h → crossL l h ≠ 0) :
    WallWalk A x (sectorPattern A x v) (sectorPattern A x (-v.1,-v.2)) (mult A x) ∧
      ∀ n, WallWalk A x (sectorPattern A x v) (sectorPattern A x (-v.1,-v.2)) n →
        mult A x ≤ n := by
  have neg : regularDirection A x (-v.1,-v.2) := by
    intro h hh hz
    have eq : evalLin h (-v.1,-v.2) = -evalLin h v := by dsimp [evalLin]; ring
    rw [eq]
    exact neg_ne_zero.mpr (reg h hh hz)
  have posC := sector_realized reg
  have negC := sector_realized neg
  have posX := (closure_iff_sector posC).mpr ⟨v,reg,rfl⟩
  have negX := (closure_iff_sector negC).mpr ⟨(-v.1,-v.2),neg,rfl⟩
  constructor
  · have path := incident_wall_walk hnz hnp posC negC posX negX
    rwa [antipodal_disagreements reg] at path
  · intro n path
    have bound := wall_walk_lower_bound path
    rwa [antipodal_disagreements reg] at bound


/-- At a point lying only on l, every incident chamber is one of the
two explicit sign patterns. The sign on l determines which one. -/
theorem only_two_at_regular {A C : Finset Line} {l : Line} {x : ℝ × ℝ}
    (hc : C ∈ chambers A) (hx : x ∈ closure {p | inReg A C p})
    (regular : ∀ h ∈ A.erase l, evalL h x ≠ 0) :
    C=pattern A l x true ∨ C=pattern A l x false := by
  have weak := (closure_iff_weak hc).mp hx
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hc).1
  have other {h : Line} (hh : h ∈ A.erase l) : h∈C ↔ 0<evalL h x := by
    have hw := weak h (Finset.mem_of_mem_erase hh)
    have ne := regular h hh
    by_cases hm : h∈C
    · rw [sgnC_mem hm,one_mul] at hw
      simpa [hm] using (lt_of_le_of_ne hw ne.symm)
    · rw [sgnC_notMem hm,neg_one_mul] at hw
      have no : ¬ 0<evalL h x := by linarith
      simp [hm,no]
  have eq (side : Bool) (on : (l∈C ↔ l∈pattern A l x side)) : C=pattern A l x side := by
    ext h
    by_cases same : h=l
    · simpa [same] using on
    by_cases ha : h∈A
    · have hh := Finset.mem_erase.mpr ⟨same,ha⟩
      exact (other hh).trans (mem_other hh x side).symm
    · have cm : h∉C := fun hm => ha (sub hm)
      cases side <;> simp [pattern,positiveOthers,ha,cm,same]
  by_cases plus : l∈C
  · exact Or.inl (eq true (by simp [pattern,plus]))
  · exact Or.inr (eq false (by simp [pattern,positiveOthers,plus]))

/-- With no interior intersection on a finite interval of l, the two
chambers seen at an interior parameter contain the whole closed edge
in their closures, including both possibly multiple endpoints. -/
theorem entire_edge_in_closure {A : Finset Line} {l : Line}
    (hl : l∈A) (hn : l.1≠0 ∨ l.2.1≠0)
    (transverse : ∀ h∈A.erase l, crossL l h≠0)
    {a t b : ℝ} (left : a<t) (right : t<b)
    (outside : ∀ h∈A.erase l, interParam l h ≤ a ∨ b ≤ interParam l h)
    (side : Bool) :
    pattern A l (linePt l t) side ∈ chambers A ∧
      ∀ u∈Set.Icc a b,
        linePt l u ∈ closure {p | inReg A (pattern A l (linePt l t) side) p} := by
  let C := pattern A l (linePt l t) side
  have reg (h : Line) (hh : h∈A.erase l) : evalL h (linePt l t)≠0 := by
    rw [evalL_linePt_eq_mul_sub (transverse h hh)]
    apply mul_ne_zero _ (transverse h hh)
    rcases outside h hh with low | high <;> linarith
  have chamber := realized hl hn _ (evalL_linePt_self hn t) reg side
  refine ⟨chamber,?_⟩
  intro u hu
  apply (closure_iff_weak chamber).mpr
  intro h hm
  by_cases same : h=l
  · subst h
    simp [evalL_linePt_self hn]
  · have hh := Finset.mem_erase.mpr ⟨same,hm⟩
    have good : 0 < sgnC C h * evalL h (linePt l t) :=
      signed_positive (reg h hh) (mem_other hh _ side)
    change 0 ≤ sgnC C h * evalL h (linePt l u)
    have rearrange (v : ℝ) : sgnC C h * evalL h (linePt l v) =
        (v-interParam l h)*(sgnC C h*crossL l h) := by
      rw [evalL_linePt_eq_mul_sub (transverse h hh)]
      ring
    rw [rearrange] at good ⊢
    obtain ⟨lo,hi⟩ := hu
    rcases outside h hh with before | after
    · have pos : 0 < t-interParam l h := by linarith
      exact mul_nonneg (by linarith) (le_of_lt (pos_of_mul_pos_right good pos.le))
    · have neg : t-interParam l h < 0 := by linarith
      rcases mul_pos_iff.mp good with impossible | both
      · linarith [impossible.1]
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) both.2.le

theorem exact_edge_chambers {A : Finset Line} {l : Line}
    (hl : l∈A) (hn : l.1≠0 ∨ l.2.1≠0)
    (transverse : ∀ h∈A.erase l, crossL l h≠0)
    {a t b : ℝ} (left : a<t) (right : t<b)
    (outside : ∀ h∈A.erase l, interParam l h ≤ a ∨ b ≤ interParam l h) :
    (chambers A).filter (fun C => ∀ u∈Set.Icc a b, linePt l u ∈ closure {p | inReg A C p}) =
      {pattern A l (linePt l t) true, pattern A l (linePt l t) false} := by
  ext C
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hc,edge⟩
    apply only_two_at_regular (l:=l) hc (edge t ⟨left.le,right.le⟩)
    intro h hh
    rw [evalL_linePt_eq_mul_sub (transverse h hh)]
    apply mul_ne_zero _ (transverse h hh)
    rcases outside h hh with low | high <;> linarith
  · rintro (rfl | rfl)
    · exact entire_edge_in_closure hl hn transverse left right outside true
    · exact entire_edge_in_closure hl hn transverse left right outside false

end
end OMA.P_Erdos101_erdos_101_R22_H1.WallCuts
