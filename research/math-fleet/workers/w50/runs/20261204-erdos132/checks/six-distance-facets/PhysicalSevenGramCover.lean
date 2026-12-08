import PhysicalGramRootAssignment

namespace Erdos132.GramProjection
open Erdos132.RoundedInterval
open Erdos132.ReflectedPattern (digit)
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)

private theorem has_input {α : Type} (xs : List α) (j : Nat) (hj : j<xs.length) :
    ∃ f, RealRootCover.atIndex xs j=some f := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => exact ⟨a,rfl⟩
    | succ j => exact ih j (by simpa using hj)

/-- The three finite calculations together force every true labeled plane
realization into one of the explicitly listed 3e-10 coordinate boxes. Only
the original edge coloring and positive pairwise distinct squared lengths are
geometric hypotheses. -/
theorem covers_every_realization (g : PositiveGramPacket.Packet) (r : RealRootCover.Packet)
    (P : Packet) (agree : aligned g r P) (greenG : PositiveGramPacket.valid g=true)
    (greenR : RealRootCover.valid r=true) (greenP : valid P=true)
    (sites : Nat → Plane) (ratio : Nat → ℝ) (pos : ∀ i, i<P.k → 0<ratio i)
    (distinct : ∀ i j, i<P.k → j<P.k → i≠j → ratio i≠ratio j)
    (edge : ∀ i j, i<7 → j<7 → i≠j → sqDist (sites i) (sites j)=ratio (digit 7 P.word i j)) :
    ∃ X Y : Nat → ℝ, X 0=0 ∧ Y 0=0 ∧ X 1=1 ∧ Y 1=0 ∧
      (∀ i j, (X i-X j)^2+(Y i-Y j)^2=sqDist (sites i) (sites j)/sqDist (sites 0) (sites 1)) ∧
      ∃ c : Nat → Int × Int, indices.map c ∈ P.centers ∧
        ∀ i, i<7 → ((c i).1:ℝ)-3≤10000000000*X i ∧ 10000000000*X i≤((c i).1:ℝ)+3 ∧
          ((c i).2:ℝ)-3≤10000000000*Y i ∧ 10000000000*Y i≤((c i).2:ℝ)+3 := by
  obtain ⟨link,n,word,k,arity,den,bays,first,wordBound⟩:=agree
  have limits : 0<P.den ∧ 1<P.k ∧ P.k≤5 := of_decide_eq_true (Bool.and_eq_true_iff.mp greenP).1
  have hk : 0<P.k := by omega
  have nz := ne_of_gt (pos 0 hk)
  let ν:=fun i=>(ratio 0)⁻¹*ratio i
  have unit : ν 0=1 := inv_mul_cancel₀ nz
  have palette : ∀ i j, i<P.k → j<P.k → i≠j → ν i≠ν j := by
    intro i j hi hj ne eq
    exact distinct i j hi hj ne (mul_left_cancel₀ (inv_ne_zero nz) eq)
  have digitBound (i j : Nat) (hi : i<7) (hj : j<7) (ne : i≠j) : digit 7 P.word i j<P.k :=
    wordBound ⟨i,hi⟩ ⟨j,hj⟩ (fun e=>ne (congrArg Fin.val e))
  have raw (i j : Nat) (hi : i<g.n) (hj : j<g.n) (ne : i≠j) :
      sqDist (sites i) (sites j)=ratio (digit g.n g.word i j % g.k) := by
    rw [n,word,k,Nat.mod_eq_of_lt (digitBound i j (n ▸ hi) (n ▸ hj) ne)]
    exact edge i j (n ▸ hi) (n ▸ hj) ne
  obtain ⟨s,leaf,ranges⟩:=select_physical_ranges P r ν greenR greenP den bays unit palette (by
    intro j hj
    obtain ⟨f,hit⟩:=has_input r.inputs j (by omega)
    exact GramRootCoupling.actual_ratio_witness g r greenG greenR link (by omega) (by omega)
      (by omega) sites ratio (by simpa only [k] using pos) (by simpa only [k] using distinct)
      raw j (k.symm ▸ hj) f hit)
  have base : sqDist (sites 0) (sites 1)=ratio 0 := by
    simpa only [first] using edge 0 1 (by decide) (by decide) (by decide)
  apply realized_coordinates P s sites limits.1 (by rw [base]; exact nz) _ leaf
  intro i j hi hj
  by_cases eq : i=j
  · subst j
    have zeroDistance : sqDist (sites i) (sites i)=0 := by simp [sqDist_coords]
    simpa [distance,zeroDistance] using zero_rep P.den
  · rw [edge i j hi hj eq,base]
    have bound := ranges (digit 7 P.word i j) (digitBound i j hi hj eq)
    simpa only [distance,if_neg eq,ν,div_eq_mul_inv,mul_comm] using bound

/-- Complete realization coverage for a fixed original word, with the exact
allowed normalized coordinate boxes recorded in its projection packet. -/
def CoversWord (P : Packet) : Prop :=
  ∀ (sites : Nat → Plane) (ratio : Nat → ℝ) (pos : ∀ i, i<P.k → 0<ratio i)
    (distinct : ∀ i j, i<P.k → j<P.k → i≠j → ratio i≠ratio j)
    (edge : ∀ i j, i<7 → j<7 → i≠j → sqDist (sites i) (sites j)=ratio (digit 7 P.word i j)),
    ∃ X Y : Nat → ℝ, X 0=0 ∧ Y 0=0 ∧ X 1=1 ∧ Y 1=0 ∧
      (∀ i j, (X i-X j)^2+(Y i-Y j)^2=sqDist (sites i) (sites j)/sqDist (sites 0) (sites 1)) ∧
      ∃ c : Nat → Int × Int, indices.map c ∈ P.centers ∧
        ∀ i, i<7 → ((c i).1:ℝ)-3≤10000000000*X i ∧ 10000000000*X i≤((c i).1:ℝ)+3 ∧
          ((c i).2:ℝ)-3≤10000000000*Y i ∧ 10000000000*Y i≤((c i).2:ℝ)+3

theorem coversWord_of_certificates (g : PositiveGramPacket.Packet) (r : RealRootCover.Packet)
    (P : Packet) (agree : aligned g r P) (gg : PositiveGramPacket.valid g=true)
    (rg : RealRootCover.valid r=true) (pg : valid P=true) : CoversWord P :=
  covers_every_realization g r P agree gg rg pg

end Erdos132.GramProjection
#print axioms Erdos132.GramProjection.covers_every_realization
#print axioms Erdos132.GramProjection.coversWord_of_certificates
