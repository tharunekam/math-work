import TerminalStarBudget
import Mathlib.Tactic.Linarith

namespace Erdos132.TerminalDiameterStars
open Finset EuclideanGeometry Erdos132.CircleIncidence
open Erdos132.TerminalCircleCover (spectrum count)
open Erdos132.TerminalStarBudget (Star certified)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- A farthest site from b cannot be the midpoint of two different sites
no farther from b. This uses the strict convexity of the Euclidean ball. -/
theorem not_midpoint (o b x y : Plane) (different : x≠y)
    (hx : dist x b≤dist o b) (hy : dist y b≤dist o b) : o+o≠x+y := by
  intro midpoint
  have ox : o≠x := by
    intro eq
    subst x
    exact different (add_left_cancel midpoint)
  have coords (i : Fin 2) : y i=o i+o i-x i := by
    have h := congrArg (fun p : Plane => p i) midpoint
    change o i+o i=x i+y i at h
    linarith only [h]
  have energy {a c : Plane} : (dist a c)^2=(a 0-c 0)^2+(a 1-c 1)^2 :=
    PlanarGram.sqDist_coords a c
  have xle : (dist x b)^2≤(dist o b)^2 := pow_le_pow_left₀ dist_nonneg hx 2
  have yle : (dist y b)^2≤(dist o b)^2 := pow_le_pow_left₀ dist_nonneg hy 2
  have positive : 0<(dist o x)^2 := pow_pos (dist_pos.mpr ox) _
  rw [energy,energy] at xle yle
  rw [energy] at positive
  rw [coords 0,coords 1] at yle
  nlinarith only [xle,yle,positive]

private theorem star_at {A : Finset Plane} {o b : Plane} {d : ℝ}
    (origin : o ∈ A) (farthest : ∀ x ∈ A, dist x b≤dist o b)
    (many : 2<(sitesOn A ⟨o,d⟩).card) : Star A d := by
  classical
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp many
  have data {x : Plane} (h : x ∈ sitesOn A ⟨o,d⟩) : x ∈ A ∧ dist o x=d := by
    obtain ⟨member,on⟩ := mem_filter.mp h
    exact ⟨member,(dist_comm o x).trans (mem_sphere.mp on)⟩
  obtain ⟨ax,dx⟩ := data hx
  obtain ⟨ay,dy⟩ := data hy
  obtain ⟨az,dz⟩ := data hz
  have independent {s t : Plane} (hs : s ∈ A) (ht : t ∈ A) (ne : s≠t)
      (ds : dist o s=d) (dt : dist o t=d) : CommonRadiusDirections.wedge (o,s) (o,t)≠0 :=
    CommonRadiusDirections.transverse o s t ne
      (not_midpoint o b s t ne (farthest s hs) (farthest t ht)) (ds.trans dt.symm)
  exact ⟨o,origin,x,ax,y,ay,z,az,dx,dy,dz,
    independent ax ay xy dx dy,independent ax az xz dx dz,independent ay az yz dy dz⟩

private noncomputable def shells (A : Finset Plane) (o : Plane) (J : Finset ℝ) : Finset Plane :=
  J.biUnion (fun d => sitesOn A ⟨o,d⟩)

private theorem shell_bound (A : Finset Plane) (o : Plane) (J : Finset ℝ) (m : ℕ)
    (limited : ∀ d ∈ J, (sitesOn A ⟨o,d⟩).card ≤ m) : (shells A o J).card ≤ J.card * m := by
  classical
  calc
    _ ≤ ∑ d ∈ J, (sitesOn A ⟨o,d⟩).card := card_biUnion_le
    _ ≤ ∑ _d ∈ J, m := sum_le_sum limited
    _ = J.card*m := by simp

private theorem far_bound {A : Finset Plane} {o b : Plane} {J : Finset ℝ}
    (origin : o ∈ A) (farthest : ∀ x ∈ A,dist x b≤dist o b)
    (realized : J ⊆ spectrum A) (positive : ∀ d ∈ J, 0<d) (size : J.card≤count A) :
    (shells A o J).card≤2*count A+(certified A).card*(4*count A) := by
  classical
  let low := J \ certified A
  let high := J ∩ certified A
  have split : shells A o J ⊆ shells A o low ∪ shells A o high := by
    intro x hx
    obtain ⟨d,hd,on⟩ := mem_biUnion.mp hx
    by_cases lock : d ∈ certified A
    · exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_inter.mpr ⟨hd,lock⟩,on⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨d,mem_sdiff.mpr ⟨hd,lock⟩,on⟩)
  have low_lim {d : ℝ} (hd : d ∈ low) : (sitesOn A ⟨o,d⟩).card≤2 := by
    by_contra! many
    have inside := mem_sdiff.mp hd
    exact inside.2 (mem_filter.mpr ⟨realized inside.1,star_at origin farthest many⟩)
  have high_lim {d : ℝ} (hd : d ∈ high) : (sitesOn A ⟨o,d⟩).card≤4*count A :=
    TerminalPacking.on_circle A ⟨o,d⟩ (positive d (mem_inter.mp hd).1)
  have lsize : low.card≤count A := (card_le_card sdiff_subset).trans size
  have hsize : high.card≤(certified A).card := card_le_card inter_subset_right
  calc
    _ ≤ (shells A o low ∪ shells A o high).card := card_le_card split
    _ ≤ (shells A o low).card+(shells A o high).card := card_union_le _ _
    _ ≤ low.card*2+high.card*(4*count A) :=
      Nat.add_le_add (shell_bound _ _ _ _ (fun _ h => low_lim h))
        (shell_bound _ _ _ _ (fun _ h => high_lim h))
    _ ≤ count A*2+(certified A).card*(4*count A) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ lsize) (Nat.mul_le_mul_right _ hsize)
    _ = _ := by omega

/-- Each uncertified shell about a diameter endpoint has at most two sites.
The bound is linear in R whenever the number C of certified radii is fixed. -/
theorem mixed (A : Finset Plane) :
    A.card≤4*((rareDistances A).card+(certified A).card+1)*(2*(certified A).card+1) := by
  classical
  let k := count A
  have kpos : 0<k := by dsimp [k,count]; omega
  have kbound : k≤(rareDistances A).card+(certified A).card+1 := by
    have one := card_le_card (TerminalStarBudget.terminal_subset A)
    have two := card_union_le (rareDistances A) (certified A)
    dsimp [k,count]
    omega
  have useful : A.card≤4*k*(2*(certified A).card+1) := by
    by_cases small : A.card≤1
    · have lhs : 1≤4*k := by omega
      exact small.trans (lhs.trans (Nat.le_mul_of_pos_right _ (by omega)))
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1<A.card)
    let P := A ×ˢ A
    have occupied : P.Nonempty := ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
    obtain ⟨⟨a,b⟩,edge,maximal⟩ := P.exists_max_image (fun e => dist e.1 e.2) occupied
    obtain ⟨ha,hb⟩ := mem_product.mp edge
    let D := dist a b
    have bound (u v : Plane) (hu : u ∈ A) (hv : v ∈ A) : dist u v≤D :=
      maximal (u,v) (mem_product.mpr ⟨hu,hv⟩)
    have dpos : 0<D := lt_of_lt_of_le (dist_pos.mpr ne) (bound x y hx hy)
    let J := TerminalAnnulus.closed (spectrum A) (D/2)
    have jsub : J ⊆ spectrum A := filter_subset _ _
    have jpos (d : ℝ) (hd : d ∈ J) : 0<d := by
      have h : D/2≤d := (mem_filter.mp hd).2.1
      linarith
    have jsize : J.card≤k := TerminalAnnulus.closed_card _ _ (by linarith)
    have farA := far_bound ha (fun u h => bound u b h hb) jsub jpos jsize
    have atB (u : Plane) (hu : u ∈ A) : dist u a≤dist b a := by
      simpa only [dist_comm b a] using bound u a hu ha
    have farB := far_bound hb atB jsub jpos jsize
    have sub : A ⊆ shells A a J ∪ shells A b J := by
      intro z hz
      have one (o : Plane) (ho : o ∈ A) (large : D/2≤dist z o) : z ∈ shells A o J := by
        have pos : 0<dist z o := by linarith
        have hit : dist z o ∈ spectrum A :=
          mem_image.mpr ⟨(z,o),mem_offDiag.mpr ⟨hz,ho,dist_pos.mp pos⟩,rfl⟩
        have band : dist z o ∈ J := mem_filter.mpr ⟨hit,large,by
          have upper := bound z o hz ho
          linarith⟩
        exact mem_biUnion.mpr ⟨dist z o,band,mem_filter.mpr ⟨hz,mem_sphere.mpr rfl⟩⟩
      by_cases large : D/2≤dist z a
      · exact mem_union_left _ (one a ha large)
      · have tri := dist_triangle a z b
        rw [dist_comm a z] at tri
        exact mem_union_right _ (one b hb (by dsimp [D] at large ⊢; linarith))
    calc
      A.card ≤ (shells A a J ∪ shells A b J).card := card_le_card sub
      _ ≤ (shells A a J).card+(shells A b J).card := card_union_le _ _
      _ ≤ (2*k+(certified A).card*(4*k))+(2*k+(certified A).card*(4*k)) :=
        Nat.add_le_add farA farB
      _ = _ := by ring
  exact useful.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 kbound))

theorem no_star (A : Finset Plane) (without : ∀ d : ℝ, ¬ Star A d) :
    A.card≤4*((rareDistances A).card+1) := by
  classical
  have empty : certified A=∅ := eq_empty_iff_forall_notMem.mpr
    (fun d hd => without d (mem_filter.mp hd).2)
  simpa only [empty,card_empty,Nat.add_zero,Nat.mul_zero,Nat.zero_add,Nat.mul_one] using mixed A

end Erdos132.TerminalDiameterStars

#print axioms Erdos132.TerminalDiameterStars.not_midpoint
#print axioms Erdos132.TerminalDiameterStars.mixed
#print axioms Erdos132.TerminalDiameterStars.no_star
