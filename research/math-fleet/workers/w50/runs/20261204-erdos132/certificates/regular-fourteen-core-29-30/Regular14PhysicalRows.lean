import Regular14DoubleRing
import Regular14PhysicalAxes
import Regular14AmbientBanks

namespace Erdos132.RegularFourteenPhysicalRows

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenCoreCounts
open RegularFourteenPinSound RegularFourteenRows PhysicalOddSpokes OddGridAxis OddGridSpectrum OddOrbitPure
open scoped Classical

noncomputable def omega28 : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/28)
def bit (v : Bool) : Nat := if v then 1 else 0
noncomputable def axis (v : Bool) : ℂ := omega28^(bit v)
noncomputable def direction (v : Bool) (i : ℕ) : ℂ := omega28^(2*i+bit v)

theorem prim28 : IsPrimitiveRoot omega28 28 := Complex.isPrimitiveRoot_exp 28 (by decide)
theorem prim14 : IsPrimitiveRoot (omega28^2) 14 := by
  have e : omega28^2=Complex.exp (2*(Real.pi:ℂ)*Complex.I/14) := by
    unfold omega28
    rw [←Complex.exp_nat_mul]
    congr 1
    norm_num <;> ring
  rw [e]
  exact Complex.isPrimitiveRoot_exp 14 (by decide)

theorem even_root (i : ℕ) : omega28^(2*i)∈grid 14 := by
  apply (mem_grid (by decide : 0<14)).mpr
  rw [pow_mul,←pow_mul,Nat.mul_comm i 14,pow_mul,prim14.pow_eq_one,one_pow]

theorem dir_root (v : Bool) (i : ℕ) : direction v i∈grid 28 := by
  apply (mem_grid (by decide : 0<28)).mpr
  unfold direction
  rw [←pow_mul,Nat.mul_comm _ 28,pow_mul,prim28.pow_eq_one,one_pow]

private theorem half_trace (k : ℕ) : trc (omega28^k)=((2*Real.cos ((k:ℝ)*angle/2):ℝ):ℂ) := by
  have unit : ‖omega28^k‖=1 := by rw [norm_pow,prim28.norm'_eq_one (by decide),one_pow]
  calc
    trc (omega28^k) = (omega28^k)+(starRingEnd ℂ) (omega28^k) := by rw [conj_unit unit];rfl
    _ = ((2*(omega28^k).re:ℝ):ℂ) := Complex.add_conj _
    _ = _ := by
      unfold omega28
      rw [←Complex.exp_nat_mul]
      have e : (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I/28)=((((k:ℝ)*angle/2:ℝ):ℂ))*Complex.I := by
        unfold angle
        push_cast
        ring
      rw [e,Complex.exp_ofReal_mul_I_re]

private noncomputable def halfTrace (n : ℕ) : ℝ := 2*Real.cos (((2*n+1:ℕ):ℝ)*angle/2)
private def normalizedEdge : Nat → Cubic
  | 0 => constant 1
  | n+1 => sub (cheb (n+1)) (normalizedEdge n)

private theorem edge_row : ∀i : Fin 7,edge i.val=normalizedEdge i.val := by decide +kernel

private theorem half_rec (n : ℕ) : halfTrace (n+1)+halfTrace n=H true*cosTrace (n+1) := by
  let x := (((2*(n+1)+1:ℕ):ℝ)*angle/2)
  let y := (((2*n+1:ℕ):ℝ)*angle/2)
  have a : (x+y)/2=((n:ℝ)+1)*angle := by dsimp [x,y];push_cast;ring
  have d : (x-y)/2=angle/2 := by dsimp [x,y];push_cast;ring
  have eq := Real.cos_add_cos x y
  rw [a,d] at eq
  change 2*Real.cos x+2*Real.cos y=(2*Real.cos (angle/2))*cosTrace (n+1)
  simp only [cosTrace,Nat.cast_add,Nat.cast_one]
  linear_combination 2*eq

private theorem half_eval : ∀n,halfTrace n=H true*value generator (normalizedEdge n)
  | 0 => by simp [halfTrace,H,normalizedEdge]
  | n+1 => by
    have e := half_rec n
    rw [half_eval n] at e
    rw [normalizedEdge,value_sub,cheb_value]
    linear_combination e

theorem trace_code (v : Bool) (i : Index v) :
    trc (direction v i.val)=((H v*value generator (vAt v i.val):ℝ):ℂ) := by
  unfold direction
  rw [half_trace]
  apply congrArg Complex.ofReal
  cases v with
  | true =>
    change halfTrace i.val=H true*value generator (edge i.val)
    rw [edge_row i]
    exact half_eval i.val
  | false =>
    have a : (((2*i.val+bit false:ℕ):ℝ)*angle/2)=(i.val:ℝ)*angle := by simp [bit];ring
    rw [a]
    change cosTrace i.val=1*value generator (vertex i.val)
    rw [one_mul]
    cases i with
    | mk n hn =>
      cases n with
      | zero => simp [cosTrace,vertex]
      | succ j =>
        have hj : j<7 := by change j+1<8 at hn;omega
        have e := old_cos (⟨j,hj⟩ : Fin 7)
        change cosTrace (j+1)=value generator (sub (constant 2) (old j))
        rw [value_sub,value_constant,e]
        norm_num

theorem grid_indices {ρ : ℂ} (hr : ρ∈grid 28) : ∃v : Bool,∃i : ℕ,ρ=direction v i := by
  obtain ⟨k,hk,e⟩ := prim28.eq_pow_of_pow_eq_one ((mem_grid (by decide : 0<28)).mp hr)
  by_cases even : k%2=0
  · refine ⟨false,k/2,?_⟩
    rw [←e]
    unfold direction
    congr 1
    simp [bit]
    omega
  · refine ⟨true,k/2,?_⟩
    rw [←e]
    unfold direction
    congr 1
    simp [bit]
    omega

private theorem projected_mem {A : Finset ℂ} {x y : ℂ} (hx : x∈A) (hy : y∈A) (ne : x≠y)
    {r : ℝ} (e : sqd x y=(r:ℂ)) : r∈(palette A).image Complex.re := by
  have h : sqd x y∈palette A := Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨sqd x y,h,congrArg Complex.re e⟩

theorem old_in {A : Finset ℂ} (core : grid 14⊆A) : O⊆(palette A).image Complex.re := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
  let z := omega28^(2*(i.val+1))
  have zg : z∈grid 14 := even_root (i.val+1)
  have one : (1:ℂ)∈grid 14 := (mem_grid (by decide : 0<14)).mpr (one_pow 14)
  have nz : z≠1 := by
    intro eq
    have p : (omega28^2)^(i.val+1)=1 := by simpa only [←pow_mul] using eq
    have mult := prim14.dvd_of_pow_eq_one p
    have bound := i.isLt
    omega
  apply projected_mem (core zg) (core one) nz
  rw [(grid_squared (by decide : 0<14) zg one).1,div_one]
  change 2-trc (omega28^(2*(i.val+1)))=((value generator (old i.val):ℝ):ℂ)
  have e : (((2*(i.val+1):ℕ):ℝ)*angle)/2=((i.val+1:ℕ):ℝ)*angle := by push_cast;ring
  rw [half_trace,old_cos i]
  unfold cosTrace
  rw [e]
  push_cast <;> ring

theorem angular_value (v : Bool) (k : ℕ) (b : ℝ) (i : Index v) :
    ∃x∈grid 14,sqd (direction v k*(b:ℂ)) x=(spokeLength v b i.val:ℂ) := by
  let r := direction v k
  let t := direction v i.val
  have ur := unit_of_root (by decide : 28≠0) ((mem_grid (by decide : 0<28)).mp (dir_root v k))
  have ut := unit_of_root (by decide : 28≠0) ((mem_grid (by decide : 0<28)).mp (dir_root v i.val))
  have rt : r*t∈grid 14 := by
    change omega28^(2*k+bit v)*omega28^(2*i.val+bit v)∈grid 14
    rw [←pow_add,show (2*k+bit v)+(2*i.val+bit v)=2*(k+i.val+bit v) by omega]
    exact even_root _
  refine ⟨r*t,rt,?_⟩
  have iso : dist (r*(b:ℂ)) (r*t)=dist (b:ℂ) t := by
    rw [dist_eq_norm,←mul_sub,norm_mul,ur,one_mul,dist_eq_norm]
  change (((dist (r*(b:ℂ)) (r*t))^2:ℝ):ℂ)=(spokeLength v b i.val:ℂ)
  rw [iso,squared _ t ut]
  have e : trc t=((H v*value generator (vAt v i.val):ℝ):ℂ) := trace_code v i
  unfold spokeLength
  simp only [Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_one]
  unfold trc at e
  rw [div_eq_mul_inv]
  push_cast at e
  linear_combination -(b:ℂ)*e

theorem angular_in {A : Finset ℂ} (core : grid 14⊆A) (v : Bool) (k : ℕ) (b : ℝ)
    (site : direction v k*(b:ℂ)∈A) (out : direction v k*(b:ℂ)∉grid 14) :
    P v b⊆(palette A).image Complex.re := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨x,hx,e⟩ := angular_value v k b i
  exact projected_mem site (core hx) (fun h => out (h.symm ▸ hx)) e

theorem old_witness {d : ℝ} (hd : d∈O) : ∃u∈grid 14,∃v∈grid 14,u≠v ∧ (dist u v)^2=d := by
  have h := old_in (A:=grid 14) (fun _ h => h) hd
  obtain ⟨q,hq,e⟩ := Finset.mem_image.mp h
  obtain ⟨⟨u,v⟩,off,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨ug,vg,ne⟩ := Finset.mem_offDiag.mp off
  exact ⟨u,ug,v,vg,ne,e⟩


#print axioms prim14
#print axioms trace_code
#print axioms grid_indices
#print axioms old_in
#print axioms angular_value
#print axioms angular_in
#print axioms old_witness

end Erdos132.RegularFourteenPhysicalRows
