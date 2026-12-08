import Eleven5521Circumcenters
import FieldCoreContext
import ReflectedGramSoundness

noncomputable section
namespace Erdos132.ElevenRoot5521
open Finset Erdos132.PlanarGram Erdos132.FieldTables
open Erdos132.NineRhombus (Site key)
open Erdos132.NineCoreSpectra (root5521)
open Erdos132.ReflectedPattern (colour)
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

private theorem sq_comm (p q : Plane) : sqDist p q=sqDist q p := by
  simp only [sqDist,dist_comm p q]

private theorem keys : ∀i j : Site,i<j →
    key root5521 i j=(colour (k:=4) root5521 i j).val := by decide +kernel
private theorem valid : ∀i j : Site,i≠j → key root5521 i j<4 := by decide +kernel

theorem shape {R : ℕ→ℝ} (f : Site ↪ Plane)
    (core : ∀i j : Site,i<j → sqDist (f i) (f j)=(R (colour (k:=4) root5521 i j).val)^2) :
    (∀r : Fin 4,(R r.val)^2=(coeff r.val:ℝ)*(R 2)^2) ∧
    (∀i j : Site,sqDist (f i) (f j)=(side i j:ℝ)*(R 2)^2) := by
  let v (k : ℕ) := if k=8 then (0:ℝ) else (R k)^2
  have real : Erdos132.NineRhombus.Realizes root5521 f v := by
    apply Erdos132.NineRhombus.of_distances f v (by simp [v])
    intro i j lt
    have h := keys i j lt
    have small := (colour (k:=4) root5521 i j).isLt
    have diff : key root5521 i j≠8 := by omega
    simpa only [v,if_neg diff,h] using core i j lt
  obtain ⟨h0,h1,h3⟩ := Erdos132.NineCoreSpectra.linear5521 f v real
  norm_num [v] at h0 h1 h3
  have ratios (r : Fin 4) : (R r.val)^2=(coeff r.val:ℝ)*(R 2)^2 := by
    fin_cases r <;> norm_num [coeff] <;> assumption
  refine ⟨ratios,?_⟩
  intro i j
  change dist (f i) (f j)^2=_
  rw [real]
  by_cases e : i=j
  · subst j
    simp [side,key,v,coeff]
  · have small := valid i j e
    simpa only [v,if_neg (show key root5521 i j≠8 by omega),side] using
      ratios ⟨key root5521 i j,small⟩

/-- Apply the squared circumcenter identity before clearing its nonzero
physical scale; the remaining numerator and denominator are integer data. -/
theorem reconstruction (f : Site ↪ Plane) (p : Plane) {L : ℝ} (nonzero : L≠0)
    (metric : ∀i j : Site,sqDist (f i) (f j)=(side i j:ℝ)*L)
    (i j k : Site) (a : sqDist (f i) p=7*L) (b : sqDist (f j) p=7*L)
    (c : sqDist (f k) p=7*L) (q : Site) :
    (G i j k:ℝ)*sqDist p (f q)=(N i j k q:ℝ)*L := by
  have eq := Erdos132.CircumcenterSpokes.pinned (f i) (f j) (f k) p (f q) (7*L) a b c
  dsimp only at eq
  rw [metric i j,metric i k,metric j k,metric i q,metric j q,metric k q] at eq
  have factor : ((G i j k:ℝ)*sqDist p (f q)-(N i j k q:ℝ)*L)*L^2=0 := by
    unfold N G
    push_cast
    linear_combination -eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (pow_ne_zero 2 nonzero))

theorem spoke_cap {R : ℕ→ℝ} (f : Site ↪ Plane) (positive : 0<R 2)
    (core : ∀i j : Site,i<j → sqDist (f i) (f j)=(R (colour (k:=4) root5521 i j).val)^2)
    (p : Plane) (outside : ∀i,p≠f i)
    (measured : ∀i,∃r≤4,dist p (f i)=R r) :
    (Finset.univ.filter fun i : Site => dist p (f i)=R 0).card≤2 := by
  classical
  let L := (R 2)^2
  have pos : 0<L := pow_pos positive 2
  obtain ⟨ratios,metric⟩ := shape f core
  have maximum : (R 0)^2=7*L := by simpa [coeff,L] using ratios 0
  have small (r : Fin 4) : (R r.val)^2≤7*L := by
    rw [ratios]
    have upper : (coeff r.val:ℝ)≤7 := by fin_cases r <;> norm_num [coeff]
    exact mul_le_mul_of_nonneg_right upper pos.le
  apply card_le_two
  intro i hi j hj k hk ij jk
  have on (q : Site) (hit : q∈Finset.univ.filter fun t : Site=>dist p (f t)=R 0) :
      sqDist p (f q)=7*L :=
    (congrArg (fun t : ℝ=>t^2) (Finset.mem_filter.mp hit).2).trans maximum
  have hi' := on i hi
  have hj' := on j hj
  have hk' := on k hk
  have g := Erdos132.CircumcenterSpokes.triangle (f i) (f j) (f k) p (7*L) hi' hj' hk'
  dsimp only at g
  rw [metric i j,metric j k,metric i k] at g
  let a : ℝ := side i j
  let b : ℝ := side j k
  let c : ℝ := side i k
  have factor : (7*(2*a*b+2*a*c+2*b*c-a^2-b^2-c^2)-a*b*c)*L^3=0 := by
    dsimp only [a,b,c,L]
    dsimp only [L] at g
    linear_combination g
  have ident := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (pow_ne_zero 3 pos.ne'))
  have test : radiusTest i j k=true := by
    apply decide_eq_true
    dsimp only [a,b,c] at ident
    exact_mod_cast ident
  obtain ⟨gpos,alt⟩ := alternatives i j k ij jk test
  have gp : 0<(G i j k:ℝ) := by exact_mod_cast gpos
  have rec (q : Site) := reconstruction f p pos.ne' metric i j k
    ((sq_comm _ _).trans hi') ((sq_comm _ _).trans hj') ((sq_comm _ _).trans hk') q
  rcases alt with ⟨q,zero⟩ | ⟨q,r,hq,hr,different⟩
  · have z := rec q
    rw [zero,Int.cast_zero,zero_mul] at z
    exact (mul_pos gp (sqDist_pos (outside q))).ne' z
  · have only (t : Site) (large : 7*G i j k<N i j k t) : sqDist p (f t)=(R 4)^2 := by
      have large' : (7:ℝ)*(G i j k:ℝ)<(N i j k t:ℝ) := by exact_mod_cast large
      have hiMul : (G i j k:ℝ)*(7*L)<(G i j k:ℝ)*sqDist p (f t) := calc
        _=((7:ℝ)*(G i j k:ℝ))*L := by ring
        _<(N i j k t:ℝ)*L := mul_lt_mul_of_pos_right large' pos
        _=_ := (rec t).symm
      have beyond : 7*L<sqDist p (f t) := lt_of_not_ge fun h =>
        (not_lt_of_ge (mul_le_mul_of_nonneg_left h gp.le)) hiMul
      obtain ⟨u,hu,e⟩ := measured t
      have sq : sqDist p (f t)=(R u)^2 := congrArg (fun y : ℝ=>y^2) e
      by_cases top : u=4
      · simpa only [top] using sq
      · have uu : u<4 := by omega
        exact False.elim ((not_lt_of_ge (small ⟨u,uu⟩)) (sq ▸ beyond))
    have e := (rec q).symm.trans ((congrArg (fun h : ℝ=>(G i j k:ℝ)*h)
        ((only q hq).trans (only r hr).symm)).trans (rec r))
    have same : (N i j k q:ℝ)=(N i j k r:ℝ) := mul_right_cancel₀ pos.ne' e
    exact different (by exact_mod_cast same)

end Erdos132.ElevenRoot5521
#print axioms Erdos132.ElevenRoot5521.shape
#print axioms Erdos132.ElevenRoot5521.reconstruction
#print axioms Erdos132.ElevenRoot5521.spoke_cap
