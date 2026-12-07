import FieldSpokePlaneOld
import FieldSpokeAnchorCover
import ExtensionAnchors

namespace Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane sqDist)
open Finset

private theorem three_or_two (M : Finset Nat) (nonempty : M.Nonempty) :
    (∃ a∈M, ∃ b∈M, ∃ c∈M, a<b ∧ b<c) ∨
    (∃ i∈M, ∃ j∈M, ∀ k∈M, k=i ∨ k=j) := by
  let a := M.min' nonempty
  have ha : a∈M := min'_mem _ _
  let B := M.erase a
  rcases B.eq_empty_or_nonempty with empty|ne
  · right
    refine ⟨a,ha,a,ha,fun k hk => Or.inl ?_⟩
    by_contra nk
    have h : k∈B := mem_erase.mpr ⟨nk,hk⟩
    simpa [empty] using h
  let b := B.min' ne
  have hb : b∈B := min'_mem _ _
  obtain ⟨ba,bm⟩ := mem_erase.mp hb
  have ab : a<b := lt_of_le_of_ne (min'_le _ _ bm) ba.symm
  rcases (B.erase b).eq_empty_or_nonempty with empty|⟨c,ch⟩
  · right
    refine ⟨a,ha,b,bm,?_⟩
    intro k hk
    by_cases ka : k=a
    · exact Or.inl ka
    · right
      by_contra kb
      have h : k∈B.erase b := mem_erase.mpr ⟨kb,mem_erase.mpr ⟨ka,hk⟩⟩
      simpa [empty] using h
  · obtain ⟨cb,cin⟩ := mem_erase.mp ch
    exact Or.inl ⟨a,ha,b,bm,c,(mem_erase.mp cin).2,ab,lt_of_le_of_ne (min'_le _ _ cin) cb.symm⟩

private theorem length_comm (s : ℝ) (a b : Plane) : length s a b=length s b a := by
  simp only [length,sqDist,dist_comm a b]

theorem noncol_of_field {r : Model} {s t : ℝ} {x : Nat → Plane}
    (chart : Chart r s t x) {a b c : Nat} (ha : a<r.n) (hb : b<r.n) (hc : c<r.n)
    (nz : (frame r a b c).G≠zero) : determinant (x a) (x b) (x c)≠0 := by
  intro h
  have phys := (represents_frame chart.root chart.realizes ha hb hc).2.2.2
  apply nz
  apply eval_injective chart.root chart.irreducible phys.1 (constant_closed _ 0)
  rw [phys.2,gram_identity,h]
  simp [zero,constant,eval]

/-- Every actual exterior site is recognized. The only row with a nonempty
exception list has a separate four-collinear-site impossibility certificate. -/
theorem recognize_point {r : Model} {s t D : ℝ} {x : Nat → Plane} {p : Plane}
    (chart : Chart r s t x) (site : Exterior r s t D x p)
    (distinct : ∀ i<r.n, ∀ j<r.n, i≠j → x i≠x j)
    (special : Option (Nat × Nat)) (short : AnchorCover.check r special=true)
    (exception : ∀ i j, AnchorCover.marked special i j=true →
      (∀ k<r.n, k≠i → k≠j → length s p (x k)∈r.palette.map (fun v => eval v t)) → False) :
    InMeasuredGroup r s t D x p := by
  classical
  let M := (range r.n).filter (fun i => length s p (x i)=D)
  obtain ⟨i,hin,hid⟩ := site.hit
  have nonempty : M.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hin,hid⟩⟩
  have info {k : Nat} (hk : k∈M) : k<r.n ∧ length s p (x k)=D :=
    ⟨mem_range.mp (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  rcases three_or_two M nonempty with ⟨a,am,b,bm,c,cm,ab,bc⟩|⟨i,im,j,jm,cover⟩
  · obtain ⟨an,ad⟩ := info am
    obtain ⟨bn,bd⟩ := info bm
    obtain ⟨cn,cd⟩ := info cm
    have same (u v : Nat) (ud : length s p (x u)=D) (vd : length s p (x v)=D) :
        sqDist p (x u)=sqDist p (x v) := by
      have h := ud.trans vd.symm
      change sqDist p (x u)/s=sqDist p (x v)/s at h
      field_simp [chart.nonzero] at h
      exact h
    have det : determinant (x a) (x b) (x c)≠0 :=
      ExtensionAnchors.equal_radii p _ _ _ (distinct a an b bn ab.ne)
        (distinct a an c cn (ab.trans bc).ne) (distinct b bn c cn bc.ne)
        (same a b ad bd) (same a c ad cd)
    apply recognized_centre chart site ab bc cn det
    · simpa only [length_comm s (x a) p,length_comm s (x b) p] using ad.trans bd.symm
    · simpa only [length_comm s (x a) p,length_comm s (x c) p] using ad.trans cd.symm
  · have old (k : Nat) (kn : k<r.n) (ki : k≠i) (kj : k≠j) :
        length s p (x k)∈r.palette.map (fun v => eval v t) := by
      rcases site.allowed k kn with h|h
      · exact h
      · exact False.elim ((cover k (mem_filter.mpr ⟨mem_range.mpr kn,h⟩)).elim ki kj)
    cases mark : AnchorCover.marked special i j with
    | true => exact False.elim (exception i j mark old)
    | false =>
      obtain ⟨a,b,c,listed,ab,bc,cn,ai,bi,ci,aj,bj,cj,nz⟩ :=
        AnchorCover.select short (info im).1 (info jm).1 mark
      have an : a<r.n := by omega
      have bn : b<r.n := by omega
      have four : r.palette.length=4 := by
        have h := chart.checked
        unfold Model.check at h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        tauto
      have ix (k) (kn : k<r.n) (ki : k≠i) (kj : k≠j) :
          ∃ z<4, Represents r.m t (r.palette.getD z zero) (length s (x k) p) := by
        rw [length_comm s (x k) p]
        exact index_of_old four chart.coefficients (old k kn ki kj)
      obtain ⟨u,hu,pu⟩ := ix a an ai aj
      obtain ⟨v,hv,pv⟩ := ix b bn bi bj
      obtain ⟨w,hw,pw⟩ := ix c cn ci cj
      exact recognized_old chart site ab bc cn listed (noncol_of_field chart an bn cn nz)
        hu hv hw pu pv pw

end Erdos132.FieldSpoke.PlaneFrame

#print axioms Erdos132.FieldSpoke.PlaneFrame.noncol_of_field
#print axioms Erdos132.FieldSpoke.PlaneFrame.recognize_point
