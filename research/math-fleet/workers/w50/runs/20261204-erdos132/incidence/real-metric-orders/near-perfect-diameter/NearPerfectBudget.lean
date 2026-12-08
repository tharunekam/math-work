import DiametralSites
import FrequencyBudget

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PinnedIncidences (edges twice_multiplicity)

def ends {m : ℕ} (a : (Fin m × Bool) ↪ Plane) : Finset Plane := Finset.univ.image a

theorem ends_card {m : ℕ} (a : (Fin m × Bool) ↪ Plane) : (ends a).card = 2*m := by
  unfold ends
  rw [Finset.card_image_of_injective _ a.injective]
  simp [Nat.mul_comm]

theorem end_mem {m : ℕ} (a : (Fin m × Bool) ↪ Plane) (t : Fin m × Bool) : a t∈ends a :=
  Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩

theorem ends_subset {m : ℕ} {S : Finset Plane} {a : (Fin m × Bool) ↪ Plane}
    (inside : ∀ t, a t∈S) : ends a ⊆ S := by
  intro x hx
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
  exact inside t

private def flip {m : ℕ} (t : Fin m × Bool) : Fin m × Bool := (t.1,!t.2)

private theorem along {m : ℕ} {a : (Fin m × Bool) ↪ Plane} {D : ℝ}
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D) (t : Fin m × Bool) :
    dist (a t) (a (flip t))=D := by
  rcases t with ⟨i,b⟩
  cases b
  · exact pairs i
  · exact (dist_comm _ _).trans (pairs i)

theorem covered_ends {m : ℕ} {a : (Fin m × Bool) ↪ Plane} {D : ℝ}
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D) :
    ∀ x∈ends a, ∃ y∈ends a, dist x y=D := by
  intro x hx
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,end_mem a (flip t),along pairs t⟩

/-- The complete canonical Erdős 132 conclusion in the perfect matching case. -/
theorem even_matching (S : Finset Plane) (m : ℕ) (size : S.card=2*m) (many : 5≤S.card)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) : 2≤(rareDistances S).card := by
  have same : ends a=S := Finset.eq_of_subset_of_card_le (ends_subset inside) (by rw [size,ends_card])
  have covered := covered_ends pairs
  rw [same] at covered
  have bound := Erdos132.DiametralSites.linear_bound upper covered
  omega

private theorem diameter_is_rare {S : Finset Plane} {D : ℝ} (dmem : D∈spectrum S) (dp : 0<D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) : D∈rareDistances S :=
  Finset.mem_filter.mpr ⟨dmem,dp,Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges S D dp upper)⟩

theorem odd_budget {S : Finset Plane} {m : ℕ} (many : 5≤m) (size : S.card=2*m+1)
    (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D) (scarce : (rareDistances S).card≤1) :
    ((spectrum S).erase D).card=m-1 ∧ pairMultiplicity S D≤m+2 := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  have ne : a (i,false)≠a (i,true) := fun eq => Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have dmem : D∈spectrum S := Finset.mem_image.mpr
    ⟨(a (i,false),a (i,true)),Finset.mem_offDiag.mpr ⟨inside _,inside _,ne⟩,pairs i⟩
  have dp : 0<D := (pairs i) ▸ dist_pos.mpr ne
  have dr := diameter_is_rare dmem dp upper
  have short_abundant (c : ℝ) (hc : c∈(spectrum S).erase D) : S.card<pairMultiplicity S c := by
    obtain ⟨diff,old⟩ := Finset.mem_erase.mp hc
    by_contra! low
    have cr : c∈rareDistances S := Finset.mem_filter.mpr ⟨old,Erdos132.CollinearRare.realized_pos old,low⟩
    exact diff ((Finset.card_le_one.mp scarce) c cr D dr)
  have sub := ends_subset inside
  have tCap : ∀ p∈ends a, ∀ q∈ends a, dist p q≤D := fun p hp q hq => upper p (sub hp) q (sub hq)
  have tr := Erdos132.DiametralSites.linear_bound tCap (covered_ends pairs)
  rw [Erdos132.DiametralSites.rare_eq_spectrum tCap (covered_ends pairs),ends_card] at tr
  have sp : spectrum (ends a) ⊆ spectrum S := by
    intro x hx
    obtain ⟨⟨p,q⟩,pq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨pt,qt,ne⟩ := Finset.mem_offDiag.mp pq
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨sub pt,sub qt,ne⟩,rfl⟩
  have lower := Finset.card_le_card sp
  have cap := Erdos132.FrequencyBudget.distinct_lt_rare_add_half S (by omega)
  have count : ((spectrum S).erase D).card=m-1 := by
    rw [Finset.card_erase_of_mem dmem]
    change (spectrum S).card < (rareDistances S).card + S.card/2 at cap
    omega
  refine ⟨count,?_⟩
  have all : S.offDiag.card = ∑ c∈spectrum S, (edges S c).card :=
    Finset.card_eq_sum_card_fiberwise (fun e h => Finset.mem_image_of_mem _ h)
  have per (c : ℝ) (hc : c∈(spectrum S).erase D) : 2*(S.card+1) ≤ (edges S c).card := by
    rw [twice_multiplicity]
    have h := short_abundant c hc
    omega
  have sum := Finset.sum_le_sum per
  have split := Finset.sum_erase_add (spectrum S) (fun c => (edges S c).card) dmem
  rw [← all,twice_multiplicity S D] at split
  have constsum : ((spectrum S).erase D).card * (2*(S.card+1)) ≤
      ∑ c∈(spectrum S).erase D, (edges S c).card := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using sum
  have total : S.offDiag.card = (2*m+1)*(2*m) := by
    rw [Finset.offDiag_card,size]
    calc
      _ = (2*m+1)*((2*m+1)-1) := by rw [Nat.mul_sub,Nat.mul_one]
      _ = _ := by rw [show 2*m+1-1=2*m by omega]
  have left := Nat.add_le_add_right constsum (2*pairMultiplicity S D)
  rw [split,total,count,size] at left
  have m1 : m-1+1=m := by omega
  have expanded := congrArg (fun z : ℕ => z*(2*m+2)) m1
  nlinarith only [left,expanded]

/-- Indices incident to at least one extra diameter within the chosen endpoints. -/
def dirtyPins {m : ℕ} (a : (Fin m × Bool) ↪ Plane) (D : ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ∃ b (t : Fin m × Bool), t.1≠i ∧ dist (a (i,b)) (a t)=D)

/-- Each dirty pin consumes a distinct oriented diameter beyond the 2m
orientations of the prescribed matching. -/
theorem dirty_pin_bound {S : Finset Plane} {m : ℕ} (D : ℝ)
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D) :
    (dirtyPins a D).card+2*m≤2*pairMultiplicity S D := by
  classical
  let E := edges S D
  let directed := fun t : Fin m × Bool => (a t,a (flip t))
  let M := Finset.univ.image directed
  have di : Function.Injective directed := fun _ _ h => a.injective (congrArg Prod.fst h)
  have msize : M.card=2*m := by
    dsimp only [M]
    rw [Finset.card_image_of_injective _ di]
    simp [Nat.mul_comm]
  have sub : M⊆E := by
    intro p hp
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨inside _,inside _,?_⟩,along pairs t⟩
    intro eq
    have same := congrArg Prod.snd (a.injective eq)
    rcases t with ⟨i,b⟩
    cases b <;> simp [flip] at same
  let I := dirtyPins a D
  have dirty (i : ↥I) : ∃ b (t : Fin m × Bool), t.1≠i.val ∧ dist (a (i.val,b)) (a t)=D :=
    (Finset.mem_filter.mp i.property).2
  choose b t diff hit using dirty
  let extra := fun i : ↥I => (a (i.val,b i),a (t i))
  have exi : Function.Injective extra := fun _ _ h =>
    Subtype.ext (congrArg Prod.fst (a.injective (congrArg Prod.fst h)))
  have extra_in (i : ↥I) : extra i∈E\M := by
    apply Finset.mem_sdiff.mpr
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨inside _,inside _,?_⟩,hit i⟩
      exact fun eq => diff i (congrArg Prod.fst (a.injective eq)).symm
    · intro h
      obtain ⟨s,_,eq⟩ := Finset.mem_image.mp h
      have l := congrArg Prod.fst (a.injective (congrArg Prod.fst eq))
      have r := congrArg Prod.fst (a.injective (congrArg Prod.snd eq))
      exact diff i (r.symm.trans l)
  have bound : I.card ≤ (E\M).card := by
    have h : Finset.univ.image extra ⊆ E\M := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact extra_in i
    have c := Finset.card_le_card h
    simpa [Finset.card_image_of_injective _ exi] using c
  have esize : E.card=2*pairMultiplicity S D := twice_multiplicity S D
  have base := Finset.card_le_card sub
  rw [esize,msize] at base
  rw [Finset.card_sdiff_of_subset sub,esize,msize] at bound
  change I.card+2*m≤2*pairMultiplicity S D
  omega

/-- If each chosen matching pair has an extra diameter to another chosen pair, its
    first endpoint witnesses one of m distinct directed diameter edges outside the
    2m matching orientations. -/
theorem clean_pins_of_double_lt_triple {S : Finset Plane} {m : ℕ} (D : ℝ)
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D) (few : 2*pairMultiplicity S D < 3*m) :
    ∃ i, ∀ b (t : Fin m × Bool), t.1≠i → dist (a (i,b)) (a t) ≠ D := by
  classical
  have bound := dirty_pin_bound D a inside pairs
  by_contra! all
  have full : dirtyPins a D=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,all i⟩
  rw [full,Finset.card_univ,Fintype.card_fin] at bound
  omega

/-- The frequent-pair budget in the odd near-perfect case gives this specialization. -/
theorem clean_pins {S : Finset Plane} {m : ℕ} (many : 5≤m) (D : ℝ)
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D) (few : pairMultiplicity S D≤m+2) :
    ∃ i, ∀ b (t : Fin m × Bool), t.1≠i → dist (a (i,b)) (a t) ≠ D :=
  clean_pins_of_double_lt_triple D a inside pairs (by omega)

#print axioms dirty_pin_bound
#print axioms clean_pins_of_double_lt_triple
#print axioms even_matching
#print axioms odd_budget
#print axioms clean_pins

end Erdos132.NearPerfectMatching
