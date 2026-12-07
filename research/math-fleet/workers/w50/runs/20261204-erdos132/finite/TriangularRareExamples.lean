import FourDistanceWitness

namespace Erdos132.TriangularRareExamples

open Finset Erdos132.PlanarGram Erdos132.TriangularModels
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

noncomputable abbrev loc := FourDistanceWitness.location
noncomputable def radius (q : ℤ) : ℝ := Real.sqrt (4*(q:ℝ))

private theorem square (p s : Point) :
    dist (loc p) (loc s)^2 = 4*((distSq p s : ℤ):ℝ) :=
  FourDistanceWitness.distance_square p s

theorem distance_iff (p s : Point) (q : ℤ) (hq : 0 ≤ q) :
    dist (loc p) (loc s) = radius q ↔ distSq p s = q := by
  have h : (0:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  constructor
  · intro eq
    have t := congrArg (fun z : ℝ => z^2) eq
    change dist (loc p) (loc s)^2 = (Real.sqrt (4*(q:ℝ)))^2 at t
    rw [Real.sq_sqrt (by positivity),square] at t
    exact_mod_cast (show (distSq p s:ℝ) = (q:ℝ) by linarith)
  · intro eq
    calc
      _ = Real.sqrt (dist (loc p) (loc s)^2) := (Real.sqrt_sq dist_nonneg).symm
      _ = radius q := by rw [square,eq]; rfl

def count {n : ℕ} (a : Fin n → Point) (q : ℤ) : ℕ :=
  ((univ : Finset (Fin n × Fin n)).filter
    (fun t => t.1 ≠ t.2 ∧ distSq (a t.1) (a t.2) = q)).card / 2

noncomputable def sites {n : ℕ} (a : Fin n → Point) : Finset Plane :=
  univ.image (fun i => loc (a i))

private theorem inj_sites {n : ℕ} (a : Fin n → Point)
    (distinct : ∀ i j, i ≠ j → distSq (a i) (a j) ≠ 0) :
    Function.Injective (fun i => loc (a i)) := by
  intro i j eq
  by_contra ne
  have s := square (a i) (a j)
  change loc (a i) = loc (a j) at eq
  rw [eq,dist_self] at s
  exact distinct i j ne (by exact_mod_cast (show (distSq (a i) (a j):ℝ) = 0 by linarith))

theorem size {n : ℕ} (a : Fin n → Point)
    (distinct : ∀ i j, i ≠ j → distSq (a i) (a j) ≠ 0) : (sites a).card = n := by
  classical
  rw [sites,card_image_of_injective _ (inj_sites a distinct)]
  simp

/-- Count the same ordered pairs before taking the official division by two. -/
theorem multiplicity {n : ℕ} (a : Fin n → Point)
    (distinct : ∀ i j, i ≠ j → distSq (a i) (a j) ≠ 0) (q : ℤ) (hq : 0 ≤ q) :
    pairMultiplicity (sites a) (radius q) = count a q := by
  classical
  let v (i : Fin n) := loc (a i)
  have vi : Function.Injective v := inj_sites a distinct
  let f : (Fin n × Fin n) ↪ (Plane × Plane) :=
    ⟨fun t => (v t.1,v t.2), fun s t eq => Prod.ext
      (vi (congrArg Prod.fst eq)) (vi (congrArg Prod.snd eq))⟩
  let I := (univ : Finset (Fin n × Fin n)).filter
    (fun t => t.1 ≠ t.2 ∧ distSq (a t.1) (a t.2) = q)
  have hi (i : Fin n) : v i ∈ sites a := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have image : I.map f = (sites a).offDiag.filter (fun t => dist t.1 t.2=radius q) := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_map.mp he
      obtain ⟨ne,eq⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hi i,hi j,vi.ne ne⟩,(distance_iff _ _ q hq).mpr eq⟩
    · rcases e with ⟨x,y⟩
      intro he
      obtain ⟨edge,eq⟩ := mem_filter.mp he
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_map.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,fun hij => ne (congrArg v hij),
        (distance_iff _ _ q hq).mp eq⟩,rfl⟩
  change ((sites a).offDiag.filter (fun t => dist t.1 t.2=radius q)).card / 2 = I.card / 2
  rw [← image,card_map]

def lightSet {n k : ℕ} (a : Fin n → Point) (code : Fin k → ℤ) : Finset (Fin k) :=
  univ.filter (fun i => 0 < count a (code i) ∧ count a (code i) ≤ n)

theorem rare_card {n k : ℕ} (a : Fin n → Point) (code : Fin k → ℤ)
    (distinct : ∀ i j, i ≠ j → distSq (a i) (a j) ≠ 0)
    (nonneg : ∀ c, 0 ≤ code c) (unique : Function.Injective code)
    (listed : ∀ i j, i ≠ j → ∃ c, distSq (a i) (a j) = code c)
    (occurs : ∀ c, ∃ i j, i ≠ j ∧ distSq (a i) (a j) = code c) :
    (rareDistances (sites a)).card = (lightSet a code).card := by
  classical
  let v (i : Fin n) := loc (a i)
  let r (c : Fin k) := radius (code c)
  have hi (i : Fin n) : v i ∈ sites a := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have size' := size a distinct
  have ri : Function.Injective r := by
    intro i j eq
    obtain ⟨s,t,_,c⟩ := occurs i
    apply unique
    exact c.symm.trans ((distance_iff _ _ _ (nonneg j)).mp
      (((distance_iff _ _ _ (nonneg i)).mpr c).trans eq))
  have image : rareDistances (sites a) = (lightSet a code).image r := by
    ext d
    constructor
    · intro hd
      obtain ⟨mem,lo,high⟩ := mem_filter.mp hd
      obtain ⟨⟨x,y⟩,edge,rfl⟩ := mem_image.mp mem
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      obtain ⟨c,hc⟩ := listed i j (fun h => ne (congrArg v h))
      have eq := (distance_iff _ _ _ (nonneg c)).mpr hc
      change 0 < pairMultiplicity (sites a) (dist (loc (a i)) (loc (a j))) at lo
      change pairMultiplicity (sites a) (dist (loc (a i)) (loc (a j))) ≤ (sites a).card at high
      rw [eq,multiplicity a distinct _ (nonneg c)] at lo high
      rw [size'] at high
      exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,lo,high⟩,eq.symm⟩
    · intro hd
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
      obtain ⟨lo,high⟩ := (mem_filter.mp hc).2
      obtain ⟨i,j,ne,q⟩ := occurs c
      have distEq := (distance_iff _ _ _ (nonneg c)).mpr q
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨(v i,v j),mem_offDiag.mpr
        ⟨hi i,hi j,(inj_sites a distinct).ne ne⟩,distEq⟩,?_⟩
      change 0 < pairMultiplicity (sites a) (radius (code c)) ∧
        pairMultiplicity (sites a) (radius (code c)) ≤ (sites a).card
      rw [multiplicity a distinct _ (nonneg c),size']
      exact ⟨lo,high⟩
  rw [image,card_image_of_injective _ ri]

private def a9 (i : Fin 9) : Point := NineTenModels.leftNine[i.val]'i.isLt
private def a10 (i : Fin 10) : Point := NineTenModels.ten[i.val]'i.isLt
private def c9 : Fin 4 → ℤ := ![1,3,4,7]
private def c10 : Fin 5 → ℤ := ![1,3,4,7,9]

/-- The displayed 9-site triangular arrangement realizes exactly three rare distances. -/
theorem example_9 : (sites a9).card = 9 ∧ (rareDistances (sites a9)).card = 3 := by
  have distn : ∀ i j : Fin 9, i ≠ j → distSq (a9 i) (a9 j) ≠ 0 := by decide
  refine ⟨size _ distn,?_⟩
  have unique : ∀ i j : Fin 4, c9 i = c9 j → i=j := by decide
  rw [rare_card a9 c9 distn (by decide) (fun {_ _} h => unique _ _ h) (by decide) (by decide)]
  decide

/-- The displayed 10-site triangular arrangement realizes exactly three rare distances. -/
theorem example_10 : (sites a10).card = 10 ∧ (rareDistances (sites a10)).card = 3 := by
  have distn : ∀ i j : Fin 10, i ≠ j → distSq (a10 i) (a10 j) ≠ 0 := by decide
  refine ⟨size _ distn,?_⟩
  have unique : ∀ i j : Fin 5, c10 i = c10 j → i=j := by decide
  rw [rare_card a10 c10 distn (by decide) (fun {_ _} h => unique _ _ h) (by decide) (by decide)]
  decide

theorem witnesses : (∃ A : Finset Plane, A.card=9 ∧ (rareDistances A).card=3) ∧
    (∃ A : Finset Plane, A.card=10 ∧ (rareDistances A).card=3) :=
  ⟨⟨_,example_9⟩,⟨_,example_10⟩⟩

end Erdos132.TriangularRareExamples
#print axioms Erdos132.TriangularRareExamples.multiplicity
#print axioms Erdos132.TriangularRareExamples.rare_card
#print axioms Erdos132.TriangularRareExamples.witnesses
