import Regular15ScalarRecovery
import PuncturedFifteenPopulation

namespace Erdos132.RegularFifteenPhysicalBanks

open RegularFifteenCoreCounts RegularFifteenCoreCounts.Quartic PhysicalOddSpokes OddGridAxis
open OddGridSpectrum OddSignedOrbit OddOrbitPure
open scoped Classical

noncomputable def evalCode (w : Quartic) : ℂ := ((value theta w:ℝ):ℂ)
noncomputable def generator : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/15)

theorem primitive : IsPrimitiveRoot generator 15 := Complex.isPrimitiveRoot_exp 15 (by decide)

theorem root_index {x : ℂ} (hx : x∈grid 15) : ∃i : Fin 15, generator^i.val=x := by
  obtain ⟨i,h,e⟩ := primitive.eq_pow_of_pow_eq_one ((mem_grid (by decide : 0<15)).mp hx)
  exact ⟨⟨i,h⟩,e⟩

theorem index_root (i : ℕ) : generator^i∈grid 15 := by
  apply (mem_grid (by decide : 0<15)).mpr
  rw [←pow_mul,Nat.mul_comm i,pow_mul,primitive.pow_eq_one,one_pow]

theorem power_trace (i : ℕ) : trc (generator^i)=((realTrace (2*i):ℝ):ℂ) := by
  have unit := unit_of_root (by decide : 15≠0) ((mem_grid (by decide : 0<15)).mp (index_root i))
  calc
    trc (generator^i) = (generator^i)+(starRingEnd ℂ) (generator^i) := by rw [conj_unit unit];rfl
    _ = ((2*(generator^i).re:ℝ):ℂ) := Complex.add_conj _
    _ = _ := by
      unfold generator realTrace phiAngle
      rw [←Complex.exp_nat_mul]
      have argument : (i:ℂ)*(2*(Real.pi:ℂ)*Complex.I/15)=
          (((((2*i:ℕ):ℝ)*(Real.pi/15)):ℝ):ℂ)*Complex.I := by push_cast;ring
      rw [argument,Complex.exp_ofReal_mul_I_re]

theorem folded_trace (k : Fin 15) :
    ∃i : Fin 8,trc (generator^k.val)=evalCode ((RegularFifteenCoreCounts.traces[i.val]?).getD (constant 0)) := by
  by_cases low : k.val<8
  · refine ⟨⟨k.val,low⟩,?_⟩
    rw [power_trace]
    exact congrArg Complex.ofReal (trace_at ⟨k.val,low⟩).symm
  · let i : Fin 8 := ⟨15-k.val,by have := k.isLt;omega⟩
    have sum : i.val+k.val=15 := by dsimp [i];have := k.isLt;omega
    have sumR : (i.val:ℝ)+(k.val:ℝ)=15 := by exact_mod_cast sum
    have arg : ((2*i.val:ℕ):ℝ)*phiAngle = 2*Real.pi-((2*k.val:ℕ):ℝ)*phiAngle := by
      unfold phiAngle
      push_cast
      linear_combination (2*Real.pi/15)*sumR
    have co : realTrace (2*i.val)=realTrace (2*k.val) := by
      simp only [realTrace,arg,Real.cos_two_pi_sub]
    refine ⟨i,?_⟩
    rw [power_trace]
    exact congrArg Complex.ofReal (co.symm.trans (trace_at i).symm)

private def traceRow (i : Fin 8) := (RegularFifteenCoreCounts.traces[i.val]?).getD (constant 0)
private theorem bank_rows :
    RegularFifteenCoreCounts.traces.toFinset=Finset.univ.image traceRow := by decide +kernel

/-- All eight canonical trace values, in the exact integer power basis. -/
theorem trace_set : OddGridSpectrum.traces 15=RegularFifteenCoreCounts.traces.toFinset.image evalCode := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨k,ek⟩ := root_index hx
    obtain ⟨i,eq⟩ := folded_trace k
    refine Finset.mem_image.mpr ⟨traceRow i,?_,?_⟩
    · rw [bank_rows]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · rw [←ek]
      exact eq.symm
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    rw [bank_rows] at hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨generator^i.val,index_root _,(power_trace i.val).trans
      (congrArg Complex.ofReal (trace_at i).symm)⟩

private theorem tabulated_old :
    RegularFifteenCoreCounts.traces.toFinset.image (sub (constant 2)) =
      insert (constant 0) old.toFinset := by decide +kernel

private theorem old_norms : old.all (fun x => decide (x.norm≠0))=true := by decide +kernel
private theorem trace_norms : RegularFifteenCoreCounts.traces.all (fun x => decide (x.norm≠0))=true := by decide +kernel

theorem old_nonzero {w : Quartic} (h : w∈old) : value theta w≠0 :=
  value_ne_of_norm theta_quartic (of_decide_eq_true (List.all_eq_true.mp old_norms w h))

theorem trace_nonzero {w : Quartic} (h : w∈RegularFifteenCoreCounts.traces) : value theta w≠0 :=
  value_ne_of_norm theta_quartic (of_decide_eq_true (List.all_eq_true.mp trace_norms w h))

private theorem value_old (w : Quartic) : evalCode (sub (constant 2) w)=2-evalCode w := by
  simp [evalCode,value_sub,value,constant]

/-- All seven nonzero unit-polygon chords correspond to the seven recorded quartics. -/
theorem chord_set : (chordBank 15).erase 0=old.toFinset.image evalCode := by
  classical
  have raw : chordBank 15=(insert (constant 0) old.toFinset).image evalCode := by
    rw [←tabulated_old]
    unfold chordBank AmbientTrace.bank
    rw [trace_set,Finset.image_image,Finset.image_image]
    apply Finset.image_congr
    intro w hw
    simp only [Function.comp_apply,value_old]
    ring
  rw [raw,Finset.image_insert]
  have z : evalCode (constant 0)=0 := by simp [evalCode,value,constant]
  have nz : (0:ℂ)∉old.toFinset.image evalCode := by
    intro h
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp h
    exact old_nonzero (List.mem_toFinset.mp hw) (Complex.ofReal_eq_zero.mp eq)
  rw [z,Finset.erase_insert nz]

/-- A label in an angular bank is encoded by a real integer-coefficient
trace and conversely. No root numbering enters the arithmetic check. -/
theorem spoke_iff (b : ℝ) (d : ℂ) : d∈radial 15 b ↔
    ∃w∈RegularFifteenCoreCounts.traces, ((1+b^2-b*value theta w:ℝ):ℂ)=d := by
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp h
    rw [trace_set] at hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    refine ⟨w,List.mem_toFinset.mp hw,?_⟩
    change 1+(b:ℂ)^2+(-(b:ℂ))*evalCode w=d at eq
    unfold evalCode at eq
    push_cast
    linear_combination eq
  · rintro ⟨w,hw,e⟩
    refine Finset.mem_image.mpr ⟨evalCode w,?_,?_⟩
    · rw [trace_set]
      exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hw)
    · change 1+(b:ℂ)^2+(-(b:ℂ))*evalCode w=d
      unfold evalCode
      push_cast at e
      linear_combination e

#print axioms folded_trace
#print axioms trace_set
#print axioms chord_set
#print axioms spoke_iff

end Erdos132.RegularFifteenPhysicalBanks
