import OddPrimaryGeometry
import CrossOnlyRarity

namespace Erdos132.OddRealRarity

open OddGridAxis PhysicalOddSpokes OddGridSpectrum OddSignedOrbit OddOrbitPure OddOrbitRows
open CyclotomicPowerWitness OddPrimaryGeometry
open scoped Classical BigOperators

noncomputable def arc (A : Finset ℂ) (d : ℂ) : Finset (ℂ×ℂ) :=
  A.offDiag.filter (fun e => sqd e.1 e.2=d)

noncomputable def rare (A : Finset ℂ) : Finset ℂ :=
  (palette A).filter (fun d => (arc A d).card≤2*A.card)

theorem rowcount (A G : Finset ℂ) (d : ℂ) (inside : ∀e∈arc A d,e.1∈G ∧ e.2∈G)
    (rows : ∀x∈G,(G.filter (fun y => sqd x y=d)).card≤2) : (arc A d).card≤2*G.card := by
  classical
  let T (x : ℂ) := (G.filter (fun y => sqd x y=d)).image (fun y => (x,y))
  have incl : arc A d⊆G.biUnion T := by
    rintro ⟨x,y⟩ he
    obtain ⟨xg,yg⟩ := inside _ he
    exact Finset.mem_biUnion.mpr ⟨x,xg,Finset.mem_image.mpr
      ⟨y,Finset.mem_filter.mpr ⟨yg,(Finset.mem_filter.mp he).2⟩,rfl⟩⟩
  have weight : (∑x∈G,(T x).card)≤∑_x∈G,(2:ℕ) :=
    Finset.sum_le_sum (fun x hx => Finset.card_image_le.trans (rows x hx))
  have combined := (Finset.card_le_card incl).trans (Finset.card_biUnion_le.trans weight)
  simpa [Nat.mul_comm] using combined

theorem core_rare {m : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    {A : Finset ℂ} (sub : grid (2*m+1)⊆A) (center : (0:ℂ)∈A)
    (only : A⊆insert 0 (grid (2*m+1))) : m≤(rare A).card := by
  classical
  let q := 2*m+1
  let G := grid q
  let O := (chordBank q).erase 0
  have pos : 0<q := by dsimp [q];omega
  have sz : m≤O.card := by
    have lower := core_size m hz
    have hi := Finset.card_insert_le (1:ℂ) O
    change m+1≤(insert (1:ℂ) O).card at lower
    omega
  have included : O⊆rare A := by
    intro d hd
    have inside := core_contained pos sub center (Finset.mem_insert_of_mem hd)
    have nonrad : d≠1 := by
      intro eq
      exact radial_missing m (eq ▸ Finset.mem_of_mem_erase hd)
    have edge {x y : ℂ} (hx : x∈A) (hy : y∈A) (ne : x≠y) (eq : sqd x y=d) : x∈G := by
      rcases Finset.mem_insert.mp (only hx) with x0|xG
      · subst x
        have yg := (Finset.mem_insert.mp (only hy)).resolve_left ne.symm
        exact False.elim (nonrad (eq.symm.trans ((symmetric 0 y).trans (center_first pos yg))))
      · exact xG
    have lim : (arc A d).card≤2*G.card := by
      apply rowcount
      · rintro ⟨x,y⟩ e
        obtain ⟨off,hit⟩ := Finset.mem_filter.mp e
        obtain ⟨xa,ya,ne⟩ := Finset.mem_offDiag.mp off
        exact ⟨edge xa ya ne hit,edge ya xa ne.symm ((symmetric y x).trans hit)⟩
      · intro x hx
        exact two_neighbors pos (nonzero_of_unit (unit_of_root pos.ne' ((mem_grid pos).mp hx))) d
    have sm := Finset.card_le_card sub
    exact Finset.mem_filter.mpr ⟨inside,by change G.card≤A.card at sm;omega⟩
  exact sz.trans (Finset.card_le_card included)

theorem orbit_rare {m : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    {A : Finset ℂ} (sub : grid (2*m+1)⊆A) (center : (0:ℂ)∈A) {b : ℝ}
    (cover : A⊆insert 0 (grid (2*m+1)∪ringSites (2*m+1) b))
    {r : ℂ} (root : r∈grid (2*m+1)) (bA : r*(b:ℂ)∈A)
    (ex : r*(b:ℂ)∉grid (2*m+1)) (bn : b≠0) : m+1≤(rare A).card+6 := by
  classical
  let q := 2*m+1
  let G := grid q
  let U := A\insert 0 G
  have pos : 0<q := by dsimp [q];omega
  letI : NeZero (2*m+1) := ⟨by omega⟩
  have odd : Odd (2*m+1) := ⟨m,by omega⟩
  obtain ⟨σ,rule⟩ := physical_double hz odd
  have valid := valid_traces pos (circleField ζ).toSubfield σ.toRingEquiv.toRingHom
    (fun t ht => root_mem hz ((mem_grid pos).mp ht)) rule
  have other : b≠1 := by rintro rfl;exact ex (by simpa using root)
  have plentiful := plenty (circleField ζ).toSubfield σ.toRingEquiv.toRingHom valid bn other
  have two := traces_degree pos hz
  have rootsize : m+1≤(traces q).card := by dsimp [q] at two ⊢;omega
  have size := outsider_size pos hz sub center b cover
  have inc : pure q b⊆rare A := by
    intro d hd
    have radialMem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1).1
    have present := radial_in_palette pos sub root b bA ex radialMem
    have member {u : ℂ} (uA : u∈A) (ru : u∈ringSites q b) : u∈U := by
      have out := besides_grid pos root ex ru
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp ru
      have notzero : u≠0 := eq ▸ mul_ne_zero
        (nonzero_of_unit (unit_of_root pos.ne' ((mem_grid pos).mp hv))) (Complex.ofReal_ne_zero.mpr bn)
      exact Finset.mem_sdiff.mpr ⟨uA,fun h => (Finset.mem_insert.mp h).elim notzero out⟩
    have bound := CrossOnlyRarity.ordered_relation A U (fun x y => sqd x y=d)
      (fun x y h => (symmetric y x).trans h)
      (fun x hx y hy ne hit => (cross_only pos b cover hd hx hy ne hit).elim
        (fun h => Or.inl (member hx h.1)) (fun h => Or.inr (member hy h.1))) 2 (by
          intro u hu
          obtain ⟨ua,away⟩ := Finset.mem_sdiff.mp hu
          have un : u≠0 := fun e => away (Finset.mem_insert.mpr (Or.inl e))
          have ug : u∉G := fun g => away (Finset.mem_insert_of_mem g)
          exact outsider_rows pos b cover hd un ug ua)
    change (arc A d).card≤2*2*U.card at bound
    change 2*U.card≤A.card at size
    exact Finset.mem_filter.mpr ⟨present,by omega⟩
  have total := Finset.card_le_card inc
  omega

theorem capped {m : ℕ} (large : 8≤m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*m+1))
    {A : Finset ℂ} (sub : grid (2*m+1)⊆A) (center : (0:ℂ)∈A)
    (cap : (palette A).card+6≤3*m) : 2≤(rare A).card := by
  classical
  obtain ⟨⟨b,cover⟩,_⟩ := geometry large hz sub center cap
  by_cases only : A⊆insert 0 (grid (2*m+1))
  · have count := core_rare hz sub center only
    omega
  have witness : ∃z∈A,z∉insert 0 (grid (2*m+1)) := by
    by_contra! missing
    exact only (fun z hz => missing z hz)
  obtain ⟨z,za,away⟩ := witness
  have nz : z≠0 := fun eq => away (Finset.mem_insert.mpr (Or.inl eq))
  have out : z∉grid (2*m+1) := fun h => away (Finset.mem_insert_of_mem h)
  have inRing := (Finset.mem_union.mp ((Finset.mem_insert.mp (cover za)).resolve_left nz)).resolve_left out
  obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp inRing
  have bn : b≠0 := by rintro rfl;exact nz (by simpa using eq.symm)
  have final := orbit_rare hz sub center cover hr (eq.symm ▸ za) (eq.symm ▸ out) bn
  omega

#print axioms rowcount
#print axioms core_rare
#print axioms orbit_rare
#print axioms capped

end Erdos132.OddRealRarity
