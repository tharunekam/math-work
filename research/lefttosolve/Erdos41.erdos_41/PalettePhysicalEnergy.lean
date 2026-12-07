module
prelude
public import PalettePhysicalLedger
public import PalettePeriods

@[expose] public section
namespace Erdos41.PalettePhysicalEnergy
open HereditaryPaletteEnergy PalettePeriods PaletteTableIndex PaletteCollisionBins 
open PrimitiveQuadFibres QuadrupleEnumeration PalettePhysicalLedger WindowEnergyExpansion
open PaletteProductTest PaletteGridNorm

private theorem cart (xs ys : List α) :
    xs.flatMap (fun x => ys.map (fun y => (x,y))) = pairs ys xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pairs,ih]

def record (z : (Nat×Nat)×(Nat×Nat)) : Quad := ⟨z.1.1,z.2.2,z.1.2,z.2.1⟩

private theorem bounds (d : Int) (M L : Nat) (pos : 0<M) (divides : (M:Int)∣d)
    (span : -((L:Int)*M)≤d ∧ d≤(L:Int)*M) :
    let j := (d/(M:Int)+(L:Int)).toNat
    j < 2*L+1 ∧ d=((j:Int)-(L:Int))*(M:Int) := by
  have p : 0<(M:Int) := by omega
  have eq := Int.ediv_mul_cancel divides
  have lo : -(L:Int)≤d/(M:Int) := Int.le_of_mul_le_mul_right
    (by rw [Int.neg_mul,eq]; exact span.1) p
  have hi : d/(M:Int)≤(L:Int) := Int.le_of_mul_le_mul_right
    (by rw [eq]; exact span.2) p
  have recover : (((d/(M:Int)+(L:Int)).toNat:Int)-(L:Int))=d/(M:Int) := by omega
  exact ⟨by omega,by rw [recover,eq]⟩

/-- The contribution from every actual modular pair collision is bounded with
the least common multiple of the true coordinate moduli. -/
theorem upper (rs : List (Residues Nat)) (sites : List Nat) (nd : sites.Nodup)
    (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (std : ∀r∈rs,∀x∈sites,Standard r x) (origin R L : Nat)
    (diam : ∀x∈sites,origin≤x ∧ x≤origin+R)
    (pos : 0<period rs) (span : 2*R≤L*period rs) :
    ((List.range (size (axes rs))).map
       (fun j => (occupancy (bin rs) (allPairs sites) j)^2)).sum
      ≤ (2*L+1)*(2*sites.length)+4*sites.length^3 := by
  let es := allPairs sites
  let cmp := coincidences es (bin rs)
  let qs := cmp.map record
  have memE (p : Nat×Nat) (hp : p∈es) : p.1∈sites ∧ p.2∈sites :=
    (mem_pairs sites sites p).mp (by simpa only [es,allPairs,cart] using hp)
  have ndE : es.Nodup := by
    rw [show es=pairs sites sites from cart _ _]
    exact pairs_distinct _ _ nd nd
  have ndCmp : cmp.Nodup := by
    apply List.Nodup.sublist List.filter_sublist
    rw [show allPairs es=pairs es es from cart _ _]
    exact pairs_distinct _ _ ndE ndE
  have ndQ : qs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ndCmp
    intro z w _ _ ne eq
    exact ne (congrArg (fun q : Quad => ((q.a,q.c),(q.e,q.b))) eq)
  have records (r : Quad) (hr : r∈qs) :
      (r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites) ∧
      ((period rs:Int)∣offset r) := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    obtain ⟨within,same⟩ := List.mem_filter.mp hz
    have both := (mem_pairs es es z).mp (by simpa only [allPairs,cart] using within)
    have x := memE z.1 both.1
    have y := memE z.2 both.2
    refine ⟨⟨x.1,y.2,x.2,y.1⟩,?_⟩
    have h := period_dvd rs z.1 z.2
      (fun r hr => ⟨std r hr _ x.1,std r hr _ x.2,std r hr _ y.1,std r hr _ y.2⟩)
      (of_decide_eq_true same)
    have eq : offset (record z)=raw z.1-raw z.2 := by
      change (z.1.1:Int)+z.2.2-z.1.2-z.2.1 = ((z.1.1:Int)-z.1.2)-((z.2.1:Int)-z.2.2)
      omega
    rw [eq]
    exact h
  let tag (r : Quad) := (offset r/(period rs:Int)+(L:Int)).toNat
  have tagOK (r : Quad) (hr : r∈qs) :
      tag r<2*L+1 ∧ offset r=((tag r:Int)-(L:Int))*(period rs:Int) := by
    obtain ⟨⟨a,b,c,e⟩,divs⟩ := records r hr
    obtain ⟨_,_⟩ := diam _ a
    obtain ⟨_,_⟩ := diam _ b
    obtain ⟨_,_⟩ := diam _ c
    obtain ⟨_,_⟩ := diam _ e
    have spanZ : (2:Int)*R≤(L:Int)*(period rs:Int) := by
      have h := Int.ofNat_le.mpr span
      simp only [Int.natCast_mul] at h
      exact h
    apply bounds (offset r) (period rs) L pos divs
    unfold offset
    omega
  have bound := covers sites unique qs ndQ (fun r hr => (records r hr).1) (2*L+1)
    tag (fun j => ((j:Int)-(L:Int))*(period rs:Int)) (fun r hr => (tagOK r hr).1)
    (fun r hr => (tagOK r hr).2)
  rw [energy_count es (bin rs) (size (axes rs)) (fun p _ => bin_lt rs p)]
  simpa only [qs,List.length_map] using bound

/-- Complete integral physical sieve, including the true B3 counting upper
bound and the product lower bound with all finite residue differences. -/
theorem finite_sieve (rs : List (Residues Nat)) (sites : List Nat) (nd : sites.Nodup)
    (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (std : ∀r∈rs,∀x∈sites,Standard r x) (origin R L : Nat)
    (diam : ∀x∈sites,origin≤x ∧ x≤origin+R)
    (pos : 0<period rs) (span : 2*R≤L*period rs) :
    sites.length^4*factors (axes rs) ≤
      (supports (axes rs))^2*nonzeroBins (axes rs)*
        ((2*L+1)*(2*sites.length)+4*sites.length^3) := by
  exact Nat.le_trans (lower_energy rs sites)
    (Nat.mul_le_mul_left _ (upper rs sites nd unique std origin R L diam pos span))

end Erdos41.PalettePhysicalEnergy
#print axioms Erdos41.PalettePhysicalEnergy.upper
#print axioms Erdos41.PalettePhysicalEnergy.finite_sieve
