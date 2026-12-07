import SignedThreeChildren

open Finset
open scoped Classical BigOperators
namespace Erdos132.SignedOneRare
open SignedValuationLevel SignedKrullLevel SignedColorCapacity SignedParentCounts
variable {I D K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

noncomputable def observed (S : Finset I) (color : I→I→D) : Finset D :=
  S.offDiag.image (fun q => color q.1 q.2)

noncomputable def rare (S : Finset I) (color : I→I→D) : Finset D :=
  (observed S color).filter (fun d => pairCount S color d≤S.card)

theorem observed_pair (S : Finset I) (color : I→I→D) {a b : I}
    (ma : a∈S) (mb : b∈S) (ne : a≠b) : color a b∈observed S color :=
  mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ma,mb,ne⟩,rfl⟩

/-- With a unique rare diameter, every physical label in a non-diameter
grade's bank is automatically abundant. Both diameter and bank labels are
witnessed by actual pairs. No abstract frequency hypothesis is used. -/
theorem abundant (v : Valuation K G) (S : Finset K) (color : K→K→D)
    {x₀ y₀ : K} (mx₀ : x₀∈S) (my₀ : y₀∈S) (d₀ : y₀≠x₀)
    (diam : pairCount S color (color x₀ y₀)≤S.card) (one : (rare S color).card≤1)
    {e : K} (ne : e≠0) (different : v e≠v (y₀-x₀)) (δ : Residue v) (nz : δ≠0)
    (signed : ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→color x y=color a b→SignedRatio v (y-x) (b-a)) :
    ∀d∈SignedBankLabels.labels v S color ne δ,S.card<pairCount S color d := by
  classical
  have first : color x₀ y₀∈rare S color :=
    mem_filter.mpr ⟨observed_pair S color mx₀ my₀ d₀.symm,diam⟩
  intro d hd
  obtain ⟨⟨a,b⟩,edge,dEq⟩ := mem_image.mp hd
  obtain ⟨⟨ma,mb,ab⟩,step⟩ := (SignedTripleCapacity.mem_edges _ _ _ _ _ _).mp edge
  change color a b=d at dEq
  by_contra! low
  have second : d∈rare S color :=
    mem_filter.mpr ⟨dEq ▸ observed_pair S color ma mb ab,low⟩
  have same := card_le_one.mp one second first
  have ratio := signed x₀ mx₀ y₀ my₀ d₀ a ma b mb ab.symm (dEq.trans same)
  exact different ((SignedThirdStructure.related_grade v ne nz step).symm.trans (ratio_value v ratio))

/-- Choose the reference step from an actual third-grade displacement,
so that the selected bank and its supply of abundant colors exist. -/
theorem reference {v : Valuation K G} (S : Finset K) (color : K→K→D) {u t : K}
    (mu : u∈S) (mt : t∈S) (du : t≠u) :
    let e := t-u
    let ne : e≠0 := sub_ne_zero.mpr du
    let δ := displacement v e ne e le_rfl
    δ≠0 ∧ (SignedBankLabels.labels v S color ne δ).Nonempty := by
  dsimp only
  let ne : t-u≠0 := sub_ne_zero.mpr du
  let δ := displacement v (t-u) ne (t-u) le_rfl
  have nz : δ≠0 := fun h => (lt_irrefl _) ((displacement_zero v _ ne _ le_rfl).mp h)
  have r : SignedRatio v (t-u) (t-u) :=
    ⟨1,by simp,Or.inl (map_one _)⟩
  have step := actual_signed_bank v ne rfl u t r
  exact ⟨nz,⟨color u t,SignedBankLabels.edge_mem v S color ne δ mu mt du.symm step⟩⟩

/-- Once the first two geometric grades have bounded the third child at
four and forced characteristic three, the *one-rare premise itself*
produces the nonempty physical bank and its rich 3k+1..12-point parent.
Neither abundant colors nor an arbitrary witness bank are inputs. -/
theorem rich (v : Valuation K G) (S : Finset K) (color : K→K→D)
    (sym : ∀x y,color x y=color y x) {x₀ y₀ u t : K}
    (mx₀ : x₀∈S) (my₀ : y₀∈S) (d₀ : y₀≠x₀) (mu : u∈S) (mt : t∈S) (du : t≠u)
    (diam : pairCount S color (color x₀ y₀)≤S.card) (one : (rare S color).card≤1)
    (different : v (t-u)≠v (y₀-x₀)) (char : (3:Residue v)=0)
    (small : ∀p a,(child S (parent v (t-u)) (digit v (t-u) (sub_ne_zero.mpr du)) p a).card≤4)
    (signed : ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→color x y=color a b→SignedRatio v (y-x) (b-a)) :
    let e := t-u
    let ne : e≠0 := sub_ne_zero.mpr du
    let δ := displacement v e ne e le_rfl
    let C := SignedBankLabels.labels v S color ne δ
    let g := subparent (parent v e) (digit v e ne) δ
    0<C.card ∧ C.card≤3 ∧
      ∃p∈S.image g,3*C.card<(cell S g p).card ∧ (cell S g p).card≤12 ∧
        C.card*(cell S g p).card<∑d∈C,pairCount (cell S g p) color d := by
  classical
  let ne : t-u≠0 := sub_ne_zero.mpr du
  let δ := displacement v (t-u) ne (t-u) le_rfl
  obtain ⟨nz,seen⟩ := reference (v:=v) S color mu mt du
  have high := abundant v S color mx₀ my₀ d₀ diam one ne different δ nz signed
  have count := SignedBankLabels.count v S color ne δ nz 4 small signed seen high
  refine ⟨card_pos.mpr seen,by omega,?_⟩
  exact SignedThreeChildren.physical v S color ne δ nz char signed small sym seen high

end Erdos132.SignedOneRare
#print axioms Erdos132.SignedOneRare.abundant
#print axioms Erdos132.SignedOneRare.rich
