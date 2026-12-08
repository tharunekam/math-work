module
public import GapCells

@[expose] public section
namespace Erdos1191.ColoredGaps
open Finset EndpointTriangle

/-- The code of the subruler lying in one color. -/
def subcode {ι : Type*} [DecidableEq ι] (b : ℕ → ℕ) (χ : ℕ → ι) (c : ι) (d : ℕ) :=
  if χ (b d)=c ∧ χ (b d+d)=c then b d else 0

private theorem positive {b : ℕ → ℕ} {x : ℕ} (hx : Mark b x) : 0<x := by
  obtain ⟨i,ip,bp,hx|hx⟩ := hx <;> omega

private theorem read {b : ℕ → ℕ} (h : Consistent b) {x y : ℕ}
    (hx : Mark b x) (hy : Mark b y) (xy : x<y) : b (y-x)=x := by
  obtain ⟨i,hi,bi,xe⟩ := hx
  obtain ⟨j,hj,bj,ye⟩ := hy
  exact h i j x y hi hj bi bj xe ye xy

private theorem decode {ι : Type*} [DecidableEq ι] {b : ℕ → ℕ} {χ : ℕ → ι} {c : ι} {d : ℕ}
    (ok : 0<subcode b χ c d) :
    subcode b χ c d=b d ∧ χ (b d)=c ∧ χ (b d+d)=c := by
  by_cases cond : χ (b d)=c ∧ χ (b d+d)=c
  · exact ⟨if_pos cond,cond⟩
  · simp [subcode,cond] at ok

private theorem from_subcode {ι : Type*} [DecidableEq ι] {b : ℕ → ℕ} {χ : ℕ → ι} {c : ι} {x : ℕ}
    (hx : Mark (subcode b χ c) x) : Mark b x ∧ χ x=c := by
  obtain ⟨d,dp,live,endpoint⟩ := hx
  obtain ⟨eq,first,last⟩ := decode live
  rw [eq] at live endpoint
  refine ⟨⟨d,dp,live,endpoint⟩,?_⟩
  rcases endpoint with e|e
  · rwa [e]
  · rwa [e]

private theorem read_color {ι : Type*} [DecidableEq ι] {b : ℕ → ℕ}
    (h : Consistent b) {χ : ℕ → ι} {c : ι} {x y : ℕ}
    (hx : Mark b x) (hy : Mark b y) (cx : χ x=c) (cy : χ y=c) (xy : x<y) :
    subcode b χ c (y-x)=x := by
  have orig := read h hx hy xy
  simp [subcode,orig,show x+(y-x)=y by omega,cx,cy]

theorem consistent {ι : Type*} [DecidableEq ι] (b : ℕ → ℕ) (h : Consistent b) (χ : ℕ → ι) (c : ι) :
    Consistent (subcode b χ c) := by
  intro i j x y ip jp bi bj xe ye xy
  obtain ⟨mx,cx⟩ := from_subcode (show Mark (subcode b χ c) x from ⟨i,ip,bi,xe⟩)
  obtain ⟨my,cy⟩ := from_subcode (show Mark (subcode b χ c) y from ⟨j,jp,bj,ye⟩)
  exact read_color h mx my cx cy xy

private theorem lift_mark {ι : Type*} [DecidableEq ι] {b : ℕ → ℕ} (h : Consistent b)
    {χ : ℕ → ι} {c : ι} {x y : ℕ} (hx : Mark b x) (hy : Mark b y)
    (cx : χ x=c) (cy : χ y=c) (ne : y≠x) : Mark (subcode b χ c) x := by
  rcases lt_or_gt_of_ne ne with yx|xy
  · have code := read_color h hy hx cy cx yx
    exact ⟨x-y,by omega,(by rw [code]; exact positive hy),Or.inr (by rw [code]; omega)⟩
  · have code := read_color h hx hy cx cy xy
    exact ⟨y-x,by omega,(by rw [code]; exact positive hx),Or.inl code.symm⟩

/-- All equal-colored pairs remain in genuine cells of the original code.
Adding colors to the partition costs one factor equal to their number. -/
theorem cells {q : ℕ} (b : ℕ → ℕ) (h : Consistent b) (χ : ℕ → Fin q)
    (E : Finset ℕ) (U G : ℕ) (gp : 0<G) (marks : ∀ x∈E,Mark b x ∧ x≤U) :
    let D := (Icc 1 G).filter (fun d => b d∈E ∧ χ (b d)=χ (b d+d))
    E.card^2 ≤ q*(U/G+1)*(E.card+2*D.card) := by
  classical
  intro D
  let C (c : Fin q) := E.filter (fun x => χ x=c)
  let R (c : Fin q) := (Icc 1 G).filter (fun d => subcode b χ c d∈C c)
  have cell (c : Fin q) :
      (C c).card^2 ≤ (U/G+1)*((C c).card+2*(R c).card) := by
    by_cases count : 1<(C c).card
    · apply GapCells.cells (subcode b χ c) (consistent b h χ c) (C c) U G gp
      intro x hx
      obtain ⟨y,hy,ne⟩ := exists_mem_ne count x
      obtain ⟨xm,xc⟩ := mem_filter.mp hx
      obtain ⟨ym,yc⟩ := mem_filter.mp hy
      exact ⟨lift_mark h (marks x xm).1 (marks y ym).1 xc yc ne,(marks x xm).2⟩
    · have size : (C c).card=0 ∨ (C c).card=1 := by omega
      rcases size with z|one
      · simp [z]
      · have keep := Nat.le_mul_of_pos_left (1+2*(R c).card) (Nat.succ_pos (U/G))
        rw [one]
        simpa only [one_pow] using (show 1≤1+2*(R c).card by omega).trans keep
  have total : E.card=∑ c, (C c).card := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have distinct : (∑ c, (R c).card)≤D.card := by
    have inj : (univ.sigma R).card≤D.card := by
      apply card_le_card_of_injOn (fun z : Σ _ : Fin q, ℕ => z.2)
      · rintro ⟨c,d⟩ hd
        obtain ⟨range,hit⟩ := mem_filter.mp (mem_sigma.mp hd).2
        obtain ⟨inE,inC⟩ := mem_filter.mp hit
        obtain ⟨eq,l,r⟩ := decode (positive (marks _ inE).1)
        rw [eq] at inE
        exact mem_filter.mpr ⟨range,inE,l.trans r.symm⟩
      · rintro ⟨c,d⟩ h1 ⟨z,e⟩ h2 eq
        change d=e at eq
        subst e
        obtain ⟨pm,pc⟩ := mem_filter.mp (mem_filter.mp (mem_sigma.mp h1).2).2
        obtain ⟨qm,qc⟩ := mem_filter.mp (mem_filter.mp (mem_sigma.mp h2).2).2
        have p := (decode (positive (marks _ pm).1)).2.1
        have q := (decode (positive (marks _ qm).1)).2.1
        obtain rfl := p.symm.trans q
        rfl
    simpa only [card_sigma] using inj
  have sum := sum_le_sum (s:=univ) (fun c _ => cell c)
  rw [←mul_sum,sum_add_distrib,←mul_sum,←total] at sum
  have cs : E.card^2 ≤ q*∑ c, (C c).card^2 := by
    rw [total]
    simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin q)) (fun _ => (1:ℕ)) (fun c => (C c).card)
  have first := cs.trans (Nat.mul_le_mul_left _ sum)
  have add := Nat.mul_le_mul_left (q*(U/G+1)) (show E.card+2*∑ c, (R c).card≤E.card+2*D.card by omega)
  nlinarith only [first,add]

end Erdos1191.ColoredGaps
#print axioms Erdos1191.ColoredGaps.consistent
#print axioms Erdos1191.ColoredGaps.cells
