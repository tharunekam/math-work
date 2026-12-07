import TwelveInputPalette
import TwelveBisectorProfiles

namespace Erdos132.TwelveSingleton
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Physical distance signatures to noncollinear anchors distinguish all sites. -/
theorem anchor_signature_injective (A : Finset Site) (nonline : ¬Collinear ℝ (A : Set Site)) :
    Function.Injective (fun x : Site => fun a : {p // p ∈ A} => dist x a.val) := by
  intro x y eq
  by_contra ne
  exact nonline (collinear_of_equal_profiles ne (fun a ha => congrFun eq ⟨a,ha⟩))

abbrev IndexEdge := Fin 12 × Fin 12

/-- Six anchor edges, twenty-four anchor-to-core-exterior edges, then fifteen
edges between the six exterior core sites. -/
def commonEdges : List IndexEdge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(0,7),(1,7),(2,7),(3,7),(0,8),(1,8),(2,8),(3,8),(0,9),(1,9),(2,9),(3,9),(4,5),(4,6),(5,6),(4,7),(5,7),(6,7),(4,8),(5,8),(6,8),(7,8),(4,9),(5,9),(6,9),(7,9),(8,9)]

def spokes10 : List IndexEdge := [(0,10),(1,10),(2,10),(3,10),(4,10),(5,10),(6,10),(7,10),(8,10),(9,10)]
def spokes11 : List IndexEdge := [(0,11),(1,11),(2,11),(3,11),(4,11),(5,11),(6,11),(7,11),(8,11),(9,11)]

def positiveEdges : List IndexEdge :=
  commonEdges ++ spokes10 ++ spokes11 ++ [(10,11)]

def bothEdges : List IndexEdge := positiveEdges ++ positiveEdges.map Prod.swap

theorem edge_laws : bothEdges.Nodup ∧ ∀ i j : Fin 12, (i,j)∈bothEdges ↔ i≠j := by
  set_option maxHeartbeats 0 in decide +kernel

noncomputable def physicalSites (f : Fin 12 ↪ Site) : Finset Site := univ.map f
noncomputable def measured (f : Fin 12 ↪ Site) (e : IndexEdge) : ℝ := dist (f e.1) (f e.2)

/-- The twelve-site histogram uses one copy of each unordered physical edge. -/
theorem physical_count (f : Fin 12 ↪ Site) (d : ℝ) :
    pairMultiplicity (physicalSites f) d = (positiveEdges.map (measured f)).count d := by
  classical
  let lift : IndexEdge → Site × Site := fun e => (f e.1,f e.2)
  have inj : Function.Injective lift := by
    intro a b h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  have nd : (bothEdges.map lift).Nodup := List.Nodup.map inj edge_laws.1
  have faces : (physicalSites f).offDiag = (bothEdges.map lift).toFinset := by
    ext w
    rcases w with ⟨x,y⟩
    constructor
    · intro hw
      obtain ⟨hx,hy,xy⟩ := mem_offDiag.mp hw
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hy
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨(i,j),(edge_laws.2 i j).mpr (fun h => xy (congrArg f h)),rfl⟩)
    · intro hw
      obtain ⟨⟨i,j⟩,ij,hxy⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      have hx := congrArg Prod.fst hxy
      have hy := congrArg Prod.snd hxy
      change f i = x at hx
      change f j = y at hy
      subst x
      subst y
      exact mem_offDiag.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,
        mem_map.mpr ⟨j,mem_univ _,rfl⟩,fun h => (edge_laws.2 i j).mp ij (f.injective h)⟩
  have filter_count (xs : List (Site × Site)) :
      xs.countP (fun e => decide (dist e.1 e.2=d)) =
        (xs.map (fun e => dist e.1 e.2)).count d := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : dist x.1 x.2=d <;>
        simp [List.countP_cons,List.count_cons,ih,h]
  have map_back : (positiveEdges.map Prod.swap).map (measured f) =
      positiveEdges.map (measured f) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e _
    exact dist_comm _ _
  have doubled : (bothEdges.map (measured f)).count d =
      2*(positiveEdges.map (measured f)).count d := by
    rw [bothEdges,List.map_append,map_back,List.count_append]
    omega
  change ((physicalSites f).offDiag.filter (fun e => dist e.1 e.2=d)).card / 2 = _
  rw [faces,nd.card_eq_countP,filter_count,List.map_map]
  change (bothEdges.map (measured f)).count d / 2 = _
  rw [doubled]
  omega

/-- Four separate chart observations suffice. The internal 45-edge material
may be reordered; each ten-spoke list is allowed its own internal enumeration. -/
theorem measured_glue {f : Fin 12 ↪ Site} {c : Card} {p q : List Nat} (value : Nat → ℝ)
    (common : (commonEdges.map (measured f)).Perm ((coreHues c).map value))
    (left : (spokes10.map (measured f)).Perm (p.map value))
    (right : (spokes11.map (measured f)).Perm (q.map value))
    (singleton : dist (f 10) (f 11)=value 5) :
    (positiveEdges.map (measured f)).Perm ((glued c p q).map value) := by
  simpa only [positiveEdges,glued,List.map_append,List.map_cons,List.map_nil,List.append_assoc,measured,singleton]
    using (((common.append left).append right).append (List.Perm.refl [value 5]))

private theorem count_value {value : Nat → ℝ}
    (separate : Set.InjOn value (↑(range 6) : Set Nat)) {i : Nat} (hi : i<6)
    (xs : List Nat) (bounded : ∀ x ∈ xs, x<6) :
    (xs.map value).count (value i) = xs.count i := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := bounded a (by simp)
    have tail := ih (fun x hx => bounded x (by simp [hx]))
    have eq : value a = value i ↔ a=i := ⟨separate (mem_range.mpr ha) (mem_range.mpr hi),congrArg value⟩
    by_cases h : a=i
    · subst a
      simp [List.count_cons,tail]
    · have h' : value a ≠ value i := fun t => h (eq.mp t)
      simp [List.count_cons,h,h',tail]

private theorem realized_of_pos {A : Finset Site} {d : ℝ} (h : 1≤pairMultiplicity A d) :
    d ∈ A.offDiag.image (fun e => dist e.1 e.2) := by
  classical
  change 1≤(A.offDiag.filter (fun e => dist e.1 e.2=d)).card/2 at h
  obtain ⟨e,he⟩ := Finset.card_pos.mp
    (by omega : 0<(A.offDiag.filter (fun e => dist e.1 e.2=d)).card)
  exact mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩

/-- The finite six-hue test equals the cardinality of the canonical real-valued
rare-distance set. Distinct hue values are needed only on the six named hues. -/
theorem physical_rare_count {f : Fin 12 ↪ Site} {c : Card} {p q : List Nat}
    {value : Nat → ℝ} (separate : Set.InjOn value (↑(range 6) : Set Nat))
    (bounded : ∀ h ∈ glued c p q, h<6)
    (chart : (positiveEdges.map (measured f)).Perm ((glued c p q).map value)) :
    (rareDistances (physicalSites f)).card = rareCount c p q := by
  classical
  let w := glued c p q
  let good := (range 6).filter fun h => 1≤w.count h ∧ w.count h≤12
  have size : (physicalSites f).card = 12 := by simp [physicalSites]
  have counts (d : ℝ) : pairMultiplicity (physicalSites f) d = (w.map value).count d :=
    (physical_count f d).trans (chart.count_eq d)
  have at_hue (h : Nat) (small : h<6) :
      pairMultiplicity (physicalSites f) (value h) = w.count h :=
    (counts (value h)).trans (count_value separate small w bounded)
  have eq : rareDistances (physicalSites f) = good.image value := by
    ext d
    constructor
    · intro hd
      obtain ⟨_,pos,cap⟩ := mem_filter.mp hd
      have positive : 0 < (w.map value).count d := by rw [←counts]; exact pos
      obtain ⟨h,hw,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp positive)
      have small := bounded h hw
      rw [at_hue h small] at pos cap
      rw [size] at cap
      exact mem_image.mpr ⟨h,mem_filter.mpr ⟨mem_range.mpr small,pos,cap⟩,rfl⟩
    · intro hd
      obtain ⟨h,hg,rfl⟩ := mem_image.mp hd
      obtain ⟨hs,pos,cap⟩ := mem_filter.mp hg
      rw [←at_hue h (mem_range.mp hs)] at pos cap
      exact mem_filter.mpr ⟨realized_of_pos pos,pos,by simpa only [size] using cap⟩
  have inj : Set.InjOn value (good : Set Nat) :=
    fun _ ha _ hb => separate (mem_filter.mp ha).1 (mem_filter.mp hb).1
  have rng : (List.range 6).toFinset = range 6 := by ext i; simp
  have nd : (List.range 6).Nodup := by simp
  rw [eq,Finset.card_image_of_injOn inj]
  have count := nd.card_eq_countP (P := fun h => 1≤w.count h ∧ w.count h≤12)
  rw [rng] at count
  exact count


def coreIndex (i : Fin 10) : Fin 12 := ⟨i.val, by have := i.isLt; omega⟩

def coreEmbedding (f : Fin 12 ↪ Site) : Fin 10 ↪ Site :=
  ⟨fun i => f (coreIndex i), fun i j h => Fin.ext (congrArg Fin.val (f.injective h))⟩

private theorem common_cover : ∀ i j : Fin 10, i≠j →
    (coreIndex i,coreIndex j) ∈ commonEdges ∨ (coreIndex j,coreIndex i) ∈ commonEdges := by
  set_option maxHeartbeats 0 in decide +kernel

/-- Equal pointed profiles would place all ten common sites on one perpendicular
bisector, although their 45 distances use only the five old hues. -/
theorem actual_profiles_differ {f : Fin 12 ↪ Site} {c : Card} {p q : List Nat}
    {value : Nat → ℝ} (core_bound : ∀ h ∈ coreHues c, h<5)
    (common : (commonEdges.map (measured f)).Perm ((coreHues c).map value))
    (left : spokes10.map (measured f)=p.map value)
    (right : spokes11.map (measured f)=q.map value) : p ≠ q := by
  classical
  let L := (range 5).image value
  have size : L.card≤5 := by simpa [L] using (card_image_le (s := range 5) (f := value))
  have cover (i j : Fin 10) (ne : i ≠ j) : dist (coreEmbedding f i) (coreEmbedding f j) ∈ L := by
    have seen : dist (coreEmbedding f i) (coreEmbedding f j) ∈ commonEdges.map (measured f) := by
      rcases common_cover i j ne with h|h
      · exact List.mem_map.mpr ⟨_,h,rfl⟩
      · exact List.mem_map.mpr ⟨_,h,dist_comm _ _⟩
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp (common.mem_iff.mp seen)
    exact mem_image.mpr ⟨k,mem_range.mpr (core_bound k hk),eq⟩
  have ne : f 10 ≠ f 11 := f.injective.ne (by decide)
  let a (i : Fin 10) := dist (f 10) (coreEmbedding f i)
  let b (i : Fin 10) := dist (f 11) (coreEmbedding f i)
  have sep : a ≠ b := ten_profiles_distinct (coreEmbedding f) ne L size cover id a b
    (fun _ => rfl) (fun _ => rfl)
  rintro rfl
  have hs := left.trans right.symm
  change List.ofFn (fun i : Fin 10 => dist (coreEmbedding f i) (f 10)) =
    List.ofFn (fun i : Fin 10 => dist (coreEmbedding f i) (f 11)) at hs
  have aligned := List.ofFn_injective hs
  apply sep
  funext i
  exact (dist_comm _ _).trans ((congrFun aligned i).trans (dist_comm _ _))

/-- Transfer the same-core finite certificate to canonical unordered Euclidean
multiplicities. The four geometric premises are measurements of the two common
eleven-site charts and of the singleton edge. -/
theorem canonical_join_of_checks {tree : Tree} {inputs : List Card}
    (forward : inputs.all (cardCheck tree)=true) (back : tree.checked inputs=true)
    {c d : Card} (hc : c∈inputs) (hd : d∈inputs) {i j : Nat} (hi : i<7) (hj : j<7)
    (same : face c i=face d j) {f : Fin 12 ↪ Site} {value : Nat → ℝ}
    (separate : Set.InjOn value (↑(range 6) : Set Nat))
    (common : (commonEdges.map (measured f)).Perm ((coreHues (face c i)).map value))
    (left : spokes10.map (measured f)=(profile c i).map value)
    (right : spokes11.map (measured f)=(profile d j).map value)
    (singleton : dist (f 10) (f 11)=value 5) : (rareDistances (physicalSites f)).card = 4 := by
  classical
  have ca := List.all_eq_true.mp forward c hc
  have da := List.all_eq_true.mp forward d hd
  have diff := actual_profiles_differ (chart_hues ca i).1 common left right
  have chart := measured_glue value common (List.Perm.of_eq left) (List.Perm.of_eq right) singleton
  exact (physical_rare_count separate (join_hues ca da i j) chart).trans
    (compatible_data forward back hc hd hi hj same diff).2.2

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.edge_laws
#print axioms Erdos132.TwelveSingleton.physical_count
#print axioms Erdos132.TwelveSingleton.measured_glue
#print axioms Erdos132.TwelveSingleton.physical_rare_count
#print axioms Erdos132.TwelveSingleton.actual_profiles_differ
#print axioms Erdos132.TwelveSingleton.canonical_join_of_checks
#print axioms Erdos132.TwelveSingleton.anchor_signature_injective
