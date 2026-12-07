import Regular15SharpUpper

namespace Erdos132.RegularFifteenSharpness

open RegularFifteenCoreCounts RegularFifteenCoreCounts.Quartic RegularFifteenPhysicalBanks
open RegularFifteenActualOffsets OddGridAxis OddGridSpectrum OddSignedOrbit OddOrbitPure
open scoped Classical

noncomputable def five : Finset ℂ :=
  (Finset.range 5).image (fun i => generator^(3*i))

noncomputable def model (c : Quartic) : Finset ℂ :=
  grid 15∪five.image (fun x => x*evalCode c)

private def key (c : Quartic) : Bool :=
  let table := RegularFifteenCoreCounts.palette c 36 false
  old.all (fun w => table.contains w) &&
  RegularFifteenCoreCounts.traces.all (fun w => table.contains (sub (add (constant 1) (sq c)) (mul c w))) &&
  (oldOffsets 36).all (fun w => table.contains (mul (sq c) w)) &&
  decide (c.norm≠0 ∧ (sub c (constant 1)).norm≠0 ∧ (add c (constant 1)).norm≠0)

private theorem both_keys : key phi=true ∧ key phiConj=true := by decide +kernel
private theorem offset_table : ∀i j : Fin 5,j<i →
    (old[min (3*i.val-3*j.val) (15-(3*i.val-3*j.val))-1]?).getD (constant 0)∈oldOffsets 36 := by
  decide +kernel

theorem five_grid : five⊆grid 15 := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact index_root _

theorem five_card : five.card=5 := by
  have inj : Set.InjOn (fun i : ℕ => generator^(3*i)) (↑(Finset.range 5) : Set ℕ) := by
    intro i hi j hj eq
    have ai := Finset.mem_range.mp hi
    have aj := Finset.mem_range.mp hj
    have e := primitive.pow_inj (by omega : 3*i<15) (by omega : 3*j<15) eq
    omega
  unfold five
  rw [Finset.card_image_of_injOn inj,Finset.card_range]

private theorem belongs_cross {x y : ℂ} (hx : x∈grid 15) (hy : y∈grid 15) (b : ℝ) :
    sqd (x*(b:ℂ)) y∈radial 15 b := by
  let t := y/x
  have pos : 0<15 := by decide
  have px := (mem_grid pos).mp hx
  have py := (mem_grid pos).mp hy
  have ux := PhysicalOddSpokes.unit_of_root pos.ne' px
  have xn := PhysicalOddSpokes.nonzero_of_unit ux
  have tG : t∈grid 15 := (mem_grid pos).mpr (by dsimp [t];rw [div_pow,py,px,div_one])
  have ut := PhysicalOddSpokes.unit_of_root pos.ne' ((mem_grid pos).mp tG)
  have yx : x*t=y := by dsimp [t];field_simp
  have iso : dist (x*(b:ℂ)) (x*t)=dist (b:ℂ) t := by
    rw [dist_eq_norm,←mul_sub,norm_mul,ux,one_mul,dist_eq_norm]
  refine Finset.mem_image.mpr ⟨PhysicalOddSpokes.trc t,Finset.mem_image_of_mem _ tG,?_⟩
  change 1+(b:ℂ)^2+(-(b:ℂ))*PhysicalOddSpokes.trc t=sqd (x*(b:ℂ)) y
  rw [←yx]
  unfold sqd
  rw [iso,PhysicalOddSpokes.squared _ t ut]
  simp only [Complex.conj_ofReal,PhysicalOddSpokes.trc,div_eq_mul_inv]
  ring

private theorem norm_off {c : Quartic} (ck : key c=true) :
    evalCode c≠0 ∧ ‖evalCode c‖≠1 := by
  have nzs := of_decide_eq_true (Bool.and_eq_true_iff.mp ck).2
  have nz := value_ne_of_norm theta_quartic nzs.1
  have p := value_ne_of_norm theta_quartic nzs.2.1
  have n := value_ne_of_norm theta_quartic nzs.2.2
  have one : value theta (constant 1)=1 := by simp [value,constant]
  rw [value_sub,one] at p
  rw [value_add,one] at n
  refine ⟨Complex.ofReal_ne_zero.mpr nz,?_⟩
  intro e
  change ‖((value theta c : ℝ):ℂ)‖=1 at e
  rw [Complex.norm_real,Real.norm_eq_abs] at e
  rcases le_total 0 (value theta c) with pos|neg
  · rw [abs_of_nonneg pos] at e
    exact p (by linarith)
  · rw [abs_of_nonpos neg] at e
    exact n (by linarith)

private theorem model_card {c : Quartic} (ck : key c=true) : (model c).card=20 := by
  obtain ⟨nz,nu⟩ := norm_off ck
  let X := five.image (fun x => x*evalCode c)
  have deg : X.card=5 := by
    change (five.image (fun x => x*evalCode c)).card=5
    rw [Finset.card_image_of_injective _ (fun u v e => mul_right_cancel₀ nz e),five_card]
  have dis : Disjoint (grid 15) X := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx ex
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ex
    have unit := PhysicalOddSpokes.unit_of_root (by decide : 15≠0)
      ((mem_grid (by decide : 0<15)).mp (five_grid hv))
    have both := PhysicalOddSpokes.unit_of_root (by decide : 15≠0)
      ((mem_grid (by decide : 0<15)).mp hx)
    exact nu (by simpa [norm_mul,unit] using both)
  change (grid 15∪X).card=20
  rw [Finset.card_union_of_disjoint dis,deg,show (grid 15).card=15 from primitive.card_nthRootsFinset]

private theorem cap_of_key {c : Quartic} (ck : key c=true) (extremal : extreme c=true) :
    (OddGridSpectrum.palette (model c)).card≤14 := by
  classical
  let table := RegularFifteenCoreCounts.palette c 36 false
  let D := table.toFinset.image evalCode
  have flags := (Bool.and_eq_true_iff.mp ck).1
  have internal := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flags).1).1
  have cross := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flags).1).2
  have secondary := (Bool.and_eq_true_iff.mp flags).2
  have encoded {w : Quartic} (hw : w∈table) : evalCode w∈D :=
    Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hw)
  have row {x y : ℂ} (hx : x∈five) (hy : y∈grid 15) : sqd (x*evalCode c) y∈D := by
    have radial := belongs_cross (five_grid hx) hy (value theta c)
    obtain ⟨w,hw,e⟩ := (spoke_iff (value theta c) _).mp radial
    have out : sub (add (constant 1) (sq c)) (mul c w)∈table := by
      simpa using (List.all_eq_true.mp cross w hw)
    have eq : evalCode (sub (add (constant 1) (sq c)) (mul c w))=sqd (x*evalCode c) y := by
      rw [←e]
      unfold evalCode
      apply congrArg Complex.ofReal
      simp only [value_sub,value_add,sq,value_mul theta_quartic]
      have one : value theta (constant 1)=1 := by simp [value,constant]
      rw [one]
      ring
    exact eq ▸ encoded out
  have edge {x y : ℂ} (hx : x∈five) (hy : y∈five) (ne : x*evalCode c≠y*evalCode c) :
      sqd (x*evalCode c) (y*evalCode c)∈D := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have ip := Finset.mem_range.mp hi
    have jp := Finset.mem_range.mp hj
    have diff : i≠j := by rintro rfl;exact ne rfl
    have one {v u : ℕ} (hv : v<5) (hu : u<5) (lt : u<v) :
        sqd (generator^(3*v)*evalCode c) (generator^(3*u)*evalCode c)∈D := by
      let w := (old[min (3*v-3*u) (15-(3*v-3*u))-1]?).getD (constant 0)
      have hw : w∈oldOffsets 36 := offset_table ⟨v,hv⟩ ⟨u,hu⟩ lt
      have tab : mul (sq c) w∈table := by simpa using (List.all_eq_true.mp secondary w hw)
      have actual := physical_offset (by omega : 3*v<15) (by omega : 3*u<3*v)
      have eq : sqd (generator^(3*v)*evalCode c) (generator^(3*u)*evalCode c)=evalCode (mul (sq c) w) := by
        change sqd (generator^(3*v)*(value theta c:ℂ)) (generator^(3*u)*(value theta c:ℂ))=_
        rw [scale_sqd,actual]
        simp only [evalCode,sq,value_mul theta_quartic,Complex.ofReal_mul,pow_two,w]
      exact eq.symm ▸ encoded tab
    by_cases lt : j<i
    · exact one ip jp lt
    · rw [symmetric]
      exact one jp ip (by omega)
  have sub : OddGridSpectrum.palette (model c)⊆D := by
    intro d hd
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx,hy,ne⟩ := Finset.mem_offDiag.mp h
    change sqd x y∈D
    rcases Finset.mem_union.mp hx with xg|xs
    · rcases Finset.mem_union.mp hy with yg|ys
      · have old : sqd x y∈(chordBank 15).erase 0 := Finset.mem_erase.mpr
          ⟨Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (dist_pos.mpr ne).ne'),grid_label (by decide : 0<15) xg yg⟩
        rw [chord_set] at old
        obtain ⟨w,hw,e⟩ := Finset.mem_image.mp old
        exact e ▸ encoded (by simpa using List.all_eq_true.mp internal w (List.mem_toFinset.mp hw))
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ys
        rw [symmetric]
        exact row hv xg
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp xs
      rcases Finset.mem_union.mp hy with yg|ys
      · exact row hu yg
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ys
        exact edge hu hv ne
  have maxSize : table.length=14 := of_decide_eq_true (Bool.and_eq_true_iff.mp extremal).1
  have bound := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (List.toFinset_card_le table))
  omega

/-- Each signed conjugate scale gives a physical twenty-site extremizer. -/
theorem two_models : (model phi).card=20 ∧ (OddGridSpectrum.palette (model phi)).card≤14 ∧
    (model phiConj).card=20 ∧ (OddGridSpectrum.palette (model phiConj)).card≤14 :=
  ⟨model_card both_keys.1,cap_of_key both_keys.1 sharp.1,
   model_card both_keys.2,cap_of_key both_keys.2 sharp.2⟩

theorem core_models (c : Quartic) : grid 15⊆model c := Finset.subset_union_left

end Erdos132.RegularFifteenSharpness

#print axioms Erdos132.RegularFifteenSharpness.two_models
#print axioms Erdos132.RegularFifteenSharpness.core_models
