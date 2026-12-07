import FieldTablesPhysical

namespace Erdos132.FieldTables
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldSpoke (Model encode)
open Erdos132.FieldSpoke.PlaneFrame

/-- Direct base-eight digit extraction, with no bound on the packed natural. -/
theorem digit_encode (cs : List Nat) (small : ∀ c∈cs, c<8) {i : Nat} (hi : i<cs.length) :
    FieldQuota.digit (encode cs) i=cs[i] := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    have hv : v<8 := small v (by simp)
    have hs : ∀ c∈vs, c<8 := fun c hc => small c (List.mem_cons_of_mem _ hc)
    cases i with
    | zero =>
      change ((v+8*encode vs)/8^0)%8=v
      simp only [pow_zero,Nat.div_one]
      omega
    | succ i =>
      have cut : (v+8*encode vs)/8=encode vs := by omega
      change ((v+8*encode vs)/8^(i+1))%8=vs[i]
      rw [pow_succ',←Nat.div_div_eq_div_mul,cut]
      exact ih hs (by simpa using hi)

theorem range_get (old : List ℝ) (D y : ℝ) (inside : y∈old ∨ y=D) :
    (old++[D]).getD (old.findIdx (fun v => decide (v=y))) 0=y := by
  classical
  induction old with
  | nil =>
    have eq : y=D := by simpa using inside
    simpa using eq.symm
  | cons v vs ih =>
    by_cases eq : v=y
    · simp [List.findIdx_cons,eq]
    · have h : y∈vs ∨ y=D := by
        simpa [show y≠v from Ne.symm eq] using inside
      simpa [List.findIdx_cons,eq] using ih h

theorem physical_digit {m : Model} (s t : ℝ) (x : Nat → Plane) (p : Plane)
    (four : m.palette.length=4) {i : Nat} (hi : i<m.n) :
    FieldQuota.digit (physicalWord m s t x p) i =
      (m.palette.map (fun v => eval v t)).findIdx (fun d => decide (d=length s p (x i))) := by
  classical
  let old := m.palette.map (fun v => eval v t)
  let label := fun j => old.findIdx (fun d => decide (d=length s p (x j)))
  let cs := (List.range m.n).map label
  have size : cs.length=m.n := by simp [cs]
  have osize : old.length=4 := by simpa [old] using four
  have small (c) (hc : c∈cs) : c<8 := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    have bound : label j≤old.length := List.findIdx_le_length
    omega
  have which : FieldQuota.digit (physicalWord m s t x p) i=label i := by
    have ih : i<cs.length := by omega
    change FieldQuota.digit (encode cs) i=label i
    rw [digit_encode cs small ih]
    simp [cs,hi]
  exact which

theorem spoke_at_site {m : Model} {s t D : ℝ} {x : Nat → Plane} {p : Plane}
    (positive : 0<s) (four : m.palette.length=4) (site : Exterior m s t D x p)
    {i : Nat} (hi : i<m.n) :
    sqDist p (x i)=s*measuredSpoke m t D (physicalWord m s t x p) i := by
  classical
  let old := m.palette.map (fun v => eval v t)
  have which := physical_digit s t x p four hi
  have e : measuredSpoke m t D (physicalWord m s t x p) i=length s p (x i) := by
    unfold measuredSpoke
    rw [which]
    exact range_get old D _ (site.allowed i hi)
  rw [e]
  unfold length
  field_simp [positive.ne']

theorem injective_physical_word (sites : Finset Plane) {m : Model} {s t D : ℝ}
    {x : Nat → Plane} (positive : 0<s) (four : m.palette.length=4)
    (site : ∀ p∈sites, Exterior m s t D x p)
    {i j k : Nat} (hi : i<m.n) (hj : j<m.n) (hk : k<m.n)
    (det : ExtensionAnchors.det (x i) (x j) (x k)≠0) :
    Set.InjOn (physicalWord m s t x) (sites : Set Plane) := by
  apply FieldQuota.word_injective sites _ (x i) (x j) (x k) det
  intro p hp q hq eq
  have compare (a : Nat) (ha : a<m.n) : sqDist p (x a)=sqDist q (x a) := by
    rw [spoke_at_site positive four (site p hp) ha,spoke_at_site positive four (site q hq) ha,eq]
  exact ⟨compare i hi,compare j hj,compare k hk⟩

end Erdos132.FieldTables

#print axioms Erdos132.FieldTables.digit_encode
#print axioms Erdos132.FieldTables.spoke_at_site
#print axioms Erdos132.FieldTables.injective_physical_word
