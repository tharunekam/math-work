prelude
import ControlledStripAllWidths
import LegalCoefficientCharts
import Init.Data.List.Pairwise

namespace Rule30MaskCount

open Rule30Control (Support legal normal word action)
open Rule30Idle (Bits)
open Rule30PhysicalStrip (legalMap quietMap attainable)
abbrev Key := Nat × Support

def keys : Nat → List Key
  | 0 => []
  | w+1 => keys w ++ (legalMasks w).map (fun s => (w,s))

theorem key_count : ∀ w, (keys w).length=degrees w
  | 0 => rfl
  | w+1 => by simp only [keys,List.length_append,List.length_map,key_count w,degrees]

theorem key_mem : ∀ w i s, (i,s) ∈ keys w ↔ i<w ∧ s.length=i ∧ legal s
  | 0,i,s => by simp [keys]
  | w+1,i,s => by
    rw [keys,List.mem_append,key_mem w i s]
    constructor
    · rintro (⟨hi,hs,hl⟩|h)
      · exact ⟨by omega,hs,hl⟩
      · obtain ⟨t,ht,he⟩ := List.mem_map.mp h
        cases he
        obtain ⟨hw,hl⟩ := (legal_members _ _).mp ht
        exact ⟨by omega,hw,hl⟩
    · rintro ⟨hi,hs,hl⟩
      by_cases e : i=w
      · cases e
        exact Or.inr (List.mem_map.mpr ⟨s,(legal_members _ _).mpr ⟨hs,hl⟩,rfl⟩)
      · exact Or.inl ⟨by omega,hs,hl⟩

theorem keys_distinct : ∀ w, (keys w).Nodup
  | 0 => .nil
  | w+1 => by
    apply List.nodup_append.mpr
    refine ⟨keys_distinct w,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact (legal_distinct w).imp (fun h eq => h (congrArg Prod.snd eq))
    · rintro ⟨i,s⟩ hs y hy he
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
      have lt := ((key_mem w i s).mp hs).1
      have eq : i=w := congrArg Prod.fst he
      omega

def fromBits : List Key → List Bool → Key → Bool
  | k::ks,b::bs,t => if t=k then b else fromBits ks bs t
  | _,_,_ => false

theorem serialize_fromBits : ∀ (ks : List Key) (bs : List Bool), ks.Nodup → ks.length=bs.length →
    ks.map (fromBits ks bs)=bs
  | [],[],_,_ => rfl
  | [],_::_,_,h => by simp at h
  | _::_,[],_,h => by simp at h
  | k::ks,b::bs,.cons sep rest,h => by
    have tail : ks.map (fromBits (k::ks) (b::bs))=ks.map (fromBits ks bs) := by
      apply List.map_congr_left
      intro t ht
      simp [fromBits,show t≠k from fun eq => sep t ht eq.symm]
    simp only [List.map_cons,tail,serialize_fromBits ks bs rest (Nat.succ.inj h)]
    simp [fromBits]

def serialize (w : Nat) (c : Chart) := (keys w).map (fun k => c k.1 k.2)
def decode (w : Nat) (bs : List Bool) : Chart := fun i s => fromBits (keys w) bs (i,s)

theorem serialize_decode (w : Nat) (bs : List Bool) (h : bs.length=degrees w) :
    serialize w (decode w bs)=bs :=
  serialize_fromBits (keys w) bs (keys_distinct w) ((key_count w).trans h.symm)

theorem serialize_physical (w : Nat) (c d : Chart) :
    action w (chartMap c w)=action w (chartMap d w) ↔ serialize w c=serialize w d := by
  rw [physical_charts_equal]
  constructor
  · intro h
    apply List.map_congr_left
    rintro ⟨i,s⟩ mem
    obtain ⟨hi,hs,hl⟩ := (key_mem w i s).mp mem
    exact h i hi s hs hl
  · intro h i hi s hs hl
    exact List.map_inj_left.mp h (i,s) ((key_mem w i s).mpr ⟨hi,hs,hl⟩)

def realCode (w : Nat) (bs : List Bool) := action w (chartMap (decode w bs) w)
def allLegal (w : Nat) := (allMasks (degrees w)).map (realCode w)

theorem realCode_injective (w : Nat) (a b : List Bool) (ha : a.length=degrees w)
    (hb : b.length=degrees w) (h : realCode w a=realCode w b) : a=b := by
  have eq := (serialize_physical w (decode w a) (decode w b)).mp h
  rwa [serialize_decode w a ha,serialize_decode w b hb] at eq

theorem allLegal_distinct (w : Nat) : (allLegal w).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (all_distinct (degrees w))
  intro a b ha hb ne he
  exact ne (realCode_injective w a b ((all_members _ _).mp ha) ((all_members _ _).mp hb) he)

theorem allLegal_members (w : Nat) (f : Bits w → Bits w) : f∈allLegal w ↔ legalMap w f := by
  constructor
  · intro h
    obtain ⟨bs,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨gs,hg,eq⟩ := Rule30Control.represents_legal_normal w _ (chart_normal (decode w bs) w)
    exact ⟨gs,hg,fun x => congrArg (fun h => action w h x) eq.symm⟩
  · rintro ⟨gs,hg,eq⟩
    obtain ⟨c,hc⟩ := chart_complete w _ (Rule30Control.normal_of_word w gs hg)
    let bs := serialize w c
    have len : bs.length=degrees w := (List.length_map ..).trans (key_count w)
    refine List.mem_map.mpr ⟨bs,(all_members _ _).mpr len,?_⟩
    have same := (serialize_physical w (decode w bs) c).mpr (serialize_decode w bs len)
    exact same.trans ((congrArg (action w) hc).trans (funext eq).symm)

def lateMaps (w s : Nat) := (allLegal w).map (fun g => quietMap w s ∘ g)

theorem number_of_late_maps (w s : Nat) : (lateMaps w s).length=2^(degrees w) := by
  simp [lateMaps,allLegal,all_count]

theorem lateMaps_distinct (w s : Nat) (hs : s≤2^w) : (lateMaps w s).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (allLegal_distinct w)
  intro g h ne eq
  apply ne
  funext x
  have atx := congrArg (fun f : Bits w → Bits w => quietMap w (2^w-s) (f x)) eq
  change Rule30Idle.iter (Rule30Idle.step false false w) (2^w-s)
      (Rule30Idle.iter (Rule30Idle.step false false w) s (g x))=
    Rule30Idle.iter (Rule30Idle.step false false w) (2^w-s)
      (Rule30Idle.iter (Rule30Idle.step false false w) s (h x)) at atx
  rwa [←Rule30Idle.iter_add,←Rule30Idle.iter_add,show s+(2^w-s)=2^w by omega,
    Rule30Idle.constant_control_period,Rule30Idle.constant_control_period] at atx

/-- At each prescribed sufficiently late time the displayed list is a
duplicate-free, complete enumeration of all physically attainable maps and
its exact size is the stated power of two. -/
theorem controlled_strip_exact_count (r w : Nat) (clock : w≤2*2^r) (rwBound : r≤w) :
    ∃ N, ∀ n, N≤n → ∀ s, s<2^r →
      (lateMaps w s).Nodup ∧ (lateMaps w s).length=2^(degrees w) ∧
      ∀ f, f∈lateMaps w s ↔ attainable w (2^r*n+s) f := by
  obtain ⟨N,hn⟩ := Rule30PhysicalMask.controlled_strip_all_widths r w clock rwBound
  refine ⟨N,?_⟩
  intro n ht s hs
  have lim : 2^r≤2^w := Nat.pow_le_pow_right (by decide) rwBound
  refine ⟨lateMaps_distinct w s (by omega),number_of_late_maps w s,?_⟩
  intro f
  rw [hn n ht s hs f]
  constructor
  · intro h
    obtain ⟨g,mem,eq⟩ := List.mem_map.mp h
    exact ⟨g,(allLegal_members w g).mp mem,eq.symm⟩
  · rintro ⟨g,mem,rfl⟩
    exact List.mem_map.mpr ⟨g,(allLegal_members w g).mpr mem,rfl⟩

#print axioms keys_distinct
#print axioms realCode_injective
#print axioms allLegal_members
#print axioms controlled_strip_exact_count

end Rule30MaskCount
