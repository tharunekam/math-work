import Regular14SingleOrbit

namespace Erdos132.RegularFourteenSharpCardinality

open RegularFourteenRows RegularFourteenPhysicalRows RegularFourteenDoubleRing RegularFourteenSingleOrbit
open OddGridAxis OddGridSpectrum OddOrbitPure OddOrbitRows PhysicalOddSpokes
open scoped Classical BigOperators

theorem twenty_eight_chords {ζ : ℂ} (hz : IsPrimitiveRoot ζ 28) : 14≤(chords (grid 28)).card := by
  classical
  let G := grid 28
  let B := G.erase 1
  have one : (1:ℂ)∈G := (mem_grid (by decide : 0<28)).mpr (one_pow 28)
  have g : G.card=28 := hz.card_nthRootsFinset
  have b : B.card=27 := by rw [show B=G.erase 1 from rfl,Finset.card_erase_of_mem one,g]
  let P := B.image (dist (1:ℂ))
  have row (d : ℝ) (_ : d∈P) : (B.filter (fun x => dist (1:ℂ) x=d)).card≤2 := by
    have sub : B.filter (fun x => dist (1:ℂ) x=d) ⊆
        G.filter (fun x => sqd 1 x=((d^2:ℝ):ℂ)) := by
      intro x hx
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h,by simp [sqd,e]⟩
    exact (Finset.card_le_card sub).trans (two_neighbors (by decide : 0<28) one_ne_zero _)
  have co : B.card≤2*P.card := calc
    B.card = ∑ d∈P,(B.filter (fun x => dist (1:ℂ) x=d)).card := Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _d∈P,(2:ℕ) := Finset.sum_le_sum row
    _ = _ := by simp [Nat.mul_comm]
  have sub : P⊆chords G := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨(1,u),Finset.mem_offDiag.mpr
      ⟨one,Finset.mem_of_mem_erase hu,Ne.symm (Finset.mem_erase.mp hu).1⟩,rfl⟩
  have final := Finset.card_le_card sub
  change 14≤(chords G).card
  omega


theorem radial_absent : (1:ℝ)∉chords (grid 28) := by
  intro h
  obtain ⟨⟨u,v⟩,off,e⟩ := Finset.mem_image.mp h
  obtain ⟨ug,vg,_⟩ := Finset.mem_offDiag.mp off
  have p := (mem_grid (by decide : 0<28)).mp ug
  have q := (mem_grid (by decide : 0<28)).mp vg
  let t := u/v
  have tp : t^28=1 := by dsimp [t];rw [div_pow,p,q,div_one]
  have tn := nonzero_of_unit (unit_of_root (by decide : 28≠0) tp)
  have square := old_squared (unit_of_root (by decide : 28≠0) p) (unit_of_root (by decide : 28≠0) q)
  change dist u v=1 at e
  rw [e] at square
  have tr : trc t=1 := by
    change (((1:ℝ)^2:ℝ):ℂ)=2-trc t at square
    norm_num at square
    linear_combination square
  have eq : t^2-t+1=0 := by
    change t+t⁻¹=1 at tr
    have m := congrArg (fun x : ℂ => x*t) tr
    change (t+t⁻¹)*t=1*t at m
    rw [add_mul,inv_mul_cancel₀ tn,one_mul] at m
    linear_combination m
  have cube : t^3=(-1:ℂ) := by linear_combination (t+1)*eq
  have last : (t^3)^9*t=1 := by rw [←pow_mul,←pow_succ];exact tp
  rw [cube] at last
  norm_num at last
  have neg : t= -1 := by first | exact last | linear_combination -last | linear_combination last
  rw [neg] at tr
  norm_num [trc] at tr

theorem central_obstruction {A : Finset ℂ} (full : grid 28⊆A) (center : (0:ℂ)∈A) :
    15≤(chords A).card := by
  let G := grid 28
  have old : chords G⊆chords A := by
    intro d hd
    obtain ⟨⟨u,v⟩,h,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ug,vg,ne⟩ := Finset.mem_offDiag.mp h
    exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨full ug,full vg,ne⟩,rfl⟩
  have one : (1:ℂ)∈G := (mem_grid (by decide : 0<28)).mpr (one_pow 28)
  have u : (1:ℝ)∈chords A := Finset.mem_image.mpr ⟨(0,1),Finset.mem_offDiag.mpr
    ⟨center,full one,zero_ne_one⟩,by norm_num [dist_eq_norm]⟩
  have together : insert 1 (chords G)⊆chords A := Finset.insert_subset u old
  have total := Finset.card_le_card together
  rw [Finset.card_insert_of_notMem radial_absent] at total
  have lower := twenty_eight_chords prim28
  change 14≤(chords G).card at lower
  omega

theorem population {A : Finset ℂ} (core : grid 14⊆A) (cap : (chords A).card≤14) : A.card≤28 := by
  classical
  by_contra! many
  let G := grid 14
  have gs : G.card=14 := prim14.card_nthRootsFinset
  have outsider : ∃z∈A,z≠0 ∧ z∉G := by
    by_contra none
    have sub : A⊆insert 0 G := by
      intro z hz
      by_cases zn : z=0
      · exact Finset.mem_insert.mpr (Or.inl zn)
      · exact Finset.mem_insert_of_mem (by by_contra no;exact none ⟨z,hz,zn,no⟩)
    have c := (Finset.card_le_card sub).trans (Finset.card_insert_le 0 G)
    omega
  obtain ⟨z,za,nz,out⟩ := outsider
  obtain ⟨v,b,bn,pin,sub⟩ := cover core cap za nz out
  let X := orbit v b
  let U := insert 0 (G∪X)
  have xc : X.card≤G.card := Finset.card_image_le
  have uc := Finset.card_union_le G X
  have ic : U.card≤(G∪X).card+1 := Finset.card_insert_le _ _
  have eq : A=U := Finset.eq_of_subset_of_card_le sub (by omega)
  have xs : X⊆A := by rw [eq];exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  by_cases unit : b^2=1
  · have half : ∀x∈G,x∈grid 28 := by
      intro x hx
      apply (mem_grid (by decide : 0<28)).mpr
      rw [show (28:ℕ)=14*2 by decide,pow_mul,(mem_grid (by decide : 0<14)).mp hx,one_pow]
    have secondary : X⊆grid 28 := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      have first : (axis v)^28=1 := by
        unfold axis
        rw [←pow_mul,Nat.mul_comm _ 28,pow_mul,prim28.pow_eq_one,one_pow]
      have bp : (b:ℂ)^28=1 := by
        have e : (b:ℂ)^2=1 := by exact_mod_cast unit
        rw [show (28:ℕ)=2*14 by decide,pow_mul,e,one_pow]
      exact (mem_grid (by decide : 0<28)).mpr (by
        simp only [mul_pow,first,(mem_grid (by decide : 0<28)).mp (half u hu),bp,one_mul])
    have big : A⊆insert 0 (grid 28) := by
      intro x hx
      rcases Finset.mem_insert.mp (sub hx) with h|union
      · exact Finset.mem_insert.mpr (Or.inl h)
      · rcases Finset.mem_union.mp union with h|h
        · exact Finset.mem_insert_of_mem (half _ h)
        · exact Finset.mem_insert_of_mem (secondary h)
    have c := Finset.card_insert_le (0:ℂ) (grid 28)
    have sz : (grid 28).card=28 := prim28.card_nthRootsFinset
    have all := Finset.eq_of_subset_of_card_le big (by omega)
    have high := central_obstruction (A:=A) (by rw [all];exact Finset.subset_insert _ _)
      (by rw [all];exact Finset.mem_insert_self _ _)
    omega
  · have sixteen := RegularFourteenDoubleRing.sixteen _ v b bn unit (old_in core) pin (scaled_contained v b bn xs)
    have bound := (squared_card A).trans cap
    omega

/-- The exceptional unit-circle grid attains the upper bound. -/
theorem regular28 : (grid 28).card=28 ∧ (chords (grid 28)).card=14 ∧ grid 14⊆grid 28 := by
  classical
  let G := grid 28
  let T := (Finset.range 14).image (fun i => dist (omega28^(i+1)) (1:ℂ))
  have good (k : ℕ) : omega28^k∈G := (mem_grid (by decide : 0<28)).mpr (by
    rw [←pow_mul,Nat.mul_comm k 28,pow_mul,prim28.pow_eq_one,one_pow])
  have one : (1:ℂ)∈G := (mem_grid (by decide : 0<28)).mpr (one_pow 28)
  have sub : chords G⊆T := by
    intro d hd
    obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨xg,yg,ne⟩ := Finset.mem_offDiag.mp h
    have xp := (mem_grid (by decide : 0<28)).mp xg
    have yp := (mem_grid (by decide : 0<28)).mp yg
    have yn := nonzero_of_unit (unit_of_root (by decide : 28≠0) yp)
    have ratio : (x/y)^28=1 := by rw [div_pow,xp,yp,div_one]
    obtain ⟨k,small,e⟩ := prim28.eq_pow_of_pow_eq_one ratio
    have positive : 0<k := by
      by_contra! zero
      have h : k=0 := by omega
      rw [h,pow_zero] at e
      exact ne (by simpa using (div_eq_iff yn).mp e.symm)
    let l := min k (28-k)
    have lp : 0<l := by dsimp [l];omega
    have ls : l≤14 := by dsimp [l];omega
    have same : trc (omega28^l)=trc (x/y) := by
      rw [←e]
      by_cases low : k≤14
      · rw [show l=k by dsimp [l];omega]
      · have total : l+k=28 := by dsimp [l];omega
        have nz := nonzero_of_unit (unit_of_root (by decide : 28≠0) ((mem_grid (by decide : 0<28)).mp (good k)))
        have f : omega28^l=(omega28^k)⁻¹ := by
          have eq : omega28^l*omega28^k=1 := by rw [←pow_add,total,prim28.pow_eq_one]
          calc
            _ = omega28^l*omega28^k*(omega28^k)⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ nz,mul_one]
            _ = _ := by rw [eq,one_mul]
        rw [f]
        simp [trc,add_comm]
    have left := (grid_squared (by decide : 0<28) xg yg).1
    have right := (grid_squared (by decide : 0<28) (good l) one).1
    rw [div_one,same] at right
    have sq : (dist (omega28^l) (1:ℂ))^2=(dist x y)^2 :=
      Complex.ofReal_injective (right.trans left.symm)
    refine Finset.mem_image.mpr ⟨l-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [show l-1+1=l by omega]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : (2:ℕ)≠0)).mp sq
  have tc : T.card≤14 := Finset.card_image_le.trans (Finset.card_range 14).le
  have upper := (Finset.card_le_card sub).trans tc
  refine ⟨prim28.card_nthRootsFinset,Nat.le_antisymm upper (twenty_eight_chords prim28),?_⟩
  intro x hx
  apply (mem_grid (by decide : 0<28)).mpr
  rw [show (28:ℕ)=14*2 by decide,pow_mul,(mem_grid (by decide : 0<14)).mp hx,one_pow]

#print axioms regular28
#print axioms radial_absent
#print axioms central_obstruction
#print axioms population

end Erdos132.RegularFourteenSharpCardinality
