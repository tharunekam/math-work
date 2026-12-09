module
prelude
public import CensoredPairRecords
public import ForwardAnchorBands
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
namespace Erdos41.UnmarkedPairPeak
open Set ListTripleBridge CrossPairProgressions CensoredPairRecords

noncomputable def sites (A : Set Nat) (X : Nat) : Finset Nat := by
  classical
  exact (Finset.range (X+1)).filter (fun x => x∈A)

noncomputable def observed (A : Set Nat) (H : Nat) : Finset Nat := by
  classical
  exact (Finset.range (H+1)).filter (InTwo (fun x => x∈A))

noncomputable def overlaps (S : Finset Nat) (d : Nat) : Finset Nat :=
  S.filter (fun s => s+d∈S)

/-- This statistic takes only the observed finite set of sum values and its physical cutoff. -/
noncomputable def peak (S : Finset Nat) (H : Nat) : Nat :=
  (Finset.Icc 1 H).sup (fun d => (overlaps S d).card)

private theorem site_mem (A : Set Nat) (X x : Nat) : x∈sites A X ↔ x∈A ∧ x≤X := by
  classical
  simp only [sites,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨le,old⟩
    exact ⟨old,by omega⟩
  · rintro ⟨old,le⟩
    exact ⟨by omega,old⟩

private theorem observed_mem (A : Set Nat) (H x : Nat) :
    x∈observed A H ↔ InTwo (fun z => z∈A) x ∧ x≤H := by
  classical
  simp only [observed,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨le,pair⟩
    exact ⟨pair,by omega⟩
  · rintro ⟨pair,le⟩
    exact ⟨by omega,pair⟩

private theorem record_mem (A : Set Nat) (H d s : Nat) :
    s∈overlaps (observed A H) d ↔
    InTwo (fun x => x∈A) s ∧ InTwo (fun x => x∈A) (s+d) ∧ s+d≤H := by
  simp only [overlaps,Finset.mem_filter,observed_mem]
  constructor
  · rintro ⟨⟨p,_⟩,q,cap⟩
    exact ⟨p,q,cap⟩
  · rintro ⟨p,q,cap⟩
    exact ⟨⟨p,by omega⟩,q,cap⟩

theorem upper (A : Set Nat) (B : Unique (fun x => x∈A)) {a b : Nat}
    (ab : FirstTwo (fun x => x∈A) a b) (X d : Nat) (pos : 0<d) :
    (overlaps (observed A (X+b)) d).card≤(sites A X).card := by
  classical
  by_cases old : ∃ l : Nat,l∈A ∧ l+d∈A
  · obtain ⟨l,hl,hg⟩ := old
    have high : b≤l+d := by
      have left := ab.2.2.2 l hl
      have right := ab.2.2.2 (l+d) hg
      have ord := ab.2.2.1
      omega
    have read (s : Nat) (hs : s∈overlaps (observed A (X+b)) d) :
        s-l∈A ∧ s-l≤X ∧ l+(s-l)=s := by
      obtain ⟨p,q,cap⟩ := (record_mem A _ _ _).mp hs
      obtain ⟨z,hz,e,f⟩ := adjacency B hl hg (by omega) p q (by omega)
      exact ⟨(show z=s-l by omega) ▸ hz,by omega,by omega⟩
    apply Finset.card_le_card_of_injOn (fun s => s-l)
    · intro s hs
      exact (site_mem A _ _).mpr ⟨(read s hs).1,(read s hs).2.1⟩
    · intro s hs t ht same
      have sEq := (read s hs).2.2
      have tEq := (read t ht).2.2
      change s-l=t-l at same
      omega
  · have absent : Absent (fun x => x∈A) d := fun z hz h => old ⟨z,hz,h⟩
    let low (s : Nat) := if h : InTwo (fun x => x∈A) s then (ordered h).choose else 0
    have chosen {s : Nat} (p : InTwo (fun x => x∈A) s) :
        low s∈A ∧ ∃ v,v∈A ∧ low s≤v ∧ low s+v=s := by
      simpa only [low,dif_pos p] using (ordered p).choose_spec
    apply Finset.card_le_card_of_injOn low
    · intro s hs
      obtain ⟨p,q,cap⟩ := (record_mem A _ _ _).mp hs
      obtain ⟨site,v,hv,ord,eq⟩ := chosen p
      exact (site_mem A _ _).mpr ⟨site,early ab (cutoff ab p q cap pos) hv ord (by omega)⟩
    · intro s hs t ht same
      obtain ⟨ps,qs,_⟩ := (record_mem A _ _ _).mp hs
      obtain ⟨pt,qt,_⟩ := (record_mem A _ _ _).mp ht
      obtain ⟨site,v,hv,_,sv⟩ := chosen ps
      obtain ⟨_,w,hw,_,tw⟩ := chosen pt
      have first : InTwo (fun x => x∈A) (low s+v+d) := by rw [sv]; exact qs
      have eq : low s+w=t := by rw [same,tw]
      have second : InTwo (fun x => x∈A) (low s+w+d) := by rw [eq]; exact qt
      have vw := disjoint_bottom B site hv hw absent first second
      omega

theorem lower (A : Set Nat) {a b : Nat} (ab : FirstTwo (fun x => x∈A) a b) (X : Nat) :
    (sites A X).card≤(overlaps (observed A (X+b)) (b-a)).card := by
  apply Finset.card_le_card_of_injOn (fun x => a+x)
  · intro x hx
    obtain ⟨old,le⟩ := (site_mem A X x).mp hx
    have lt := ab.2.2.1
    apply (record_mem A _ _ _).mpr
    change InTwo (fun z => z∈A) (a+x) ∧
      InTwo (fun z => z∈A) (a+x+(b-a)) ∧ a+x+(b-a)≤X+b
    exact ⟨⟨a,x,ab.1,old,rfl⟩,⟨b,x,ab.2.1,old,by omega⟩,by omega⟩
  · intro x _ y _ same
    change a+x=a+y at same
    omega

theorem exact_count (A : Set Nat) (B : Unique (fun x => x∈A)) {a b : Nat}
    (ab : FirstTwo (fun x => x∈A) a b) (X : Nat) :
    peak (observed A (X+b)) (X+b)=(sites A X).card := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro d mem
    exact upper A B ab X d (Finset.mem_Icc.mp mem).1
  · have ord := ab.2.2.1
    have inside : b-a∈Finset.Icc 1 (X+b) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    exact (lower A ab X).trans (Finset.le_sup (f:=fun d => (overlaps (observed A (X+b)) d).card) inside)

theorem first_overlap (A : Set Nat) (B : Unique (fun x => x∈A)) {a b : Nat}
    (ab : FirstTwo (fun x => x∈A) a b) (X : Nat) :
    (overlaps (observed A (X+b)) (b-a)).card=(sites A X).card := by
  have lt := ab.2.2.1
  exact Nat.le_antisymm (upper A B ab X (b-a) (by omega)) (lower A ab X)

noncomputable def zeroAdjustment (A : Set Nat) : Nat := by
  classical
  exact if 0∈A then 1 else 0

theorem positive_count (A : Set Nat) (B : Unique (fun x => x∈A)) {a b : Nat}
    (ab : FirstTwo (fun x => x∈A) a b) (X : Nat) :
    peak (observed A (X+b)) (X+b) - zeroAdjustment A=(A∩Icc 1 X).ncard := by
  classical
  unfold zeroAdjustment
  rw [exact_count A B ab,←ForwardAnchorBands.card]
  have er : (sites A X).erase 0=ForwardAnchorBands.sites A X := by
    ext x
    rw [Finset.mem_erase,site_mem,ForwardAnchorBands.member]
    constructor
    · rintro ⟨nz,old,le⟩
      exact ⟨old,by omega,le⟩
    · rintro ⟨old,pos,le⟩
      exact ⟨by omega,old,le⟩
  rw [←er]
  by_cases z : 0∈A
  · have mem := (site_mem A X 0).mpr ⟨z,Nat.zero_le _⟩
    rw [if_pos z,Finset.card_erase_of_mem mem]
  · have absent : 0∉sites A X := fun m => z ((site_mem A X 0).mp m).1
    rw [if_neg z,Nat.sub_zero]
    congr 1
    ext x
    simp only [Finset.mem_erase]
    exact ⟨fun hx => ⟨fun e => absent (e ▸ hx),hx⟩,fun hx => hx.2⟩

end Erdos41.UnmarkedPairPeak
#print axioms Erdos41.UnmarkedPairPeak.upper
#print axioms Erdos41.UnmarkedPairPeak.lower
#print axioms Erdos41.UnmarkedPairPeak.exact_count
#print axioms Erdos41.UnmarkedPairPeak.first_overlap
#print axioms Erdos41.UnmarkedPairPeak.positive_count
