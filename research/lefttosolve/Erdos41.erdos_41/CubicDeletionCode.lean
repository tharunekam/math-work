module
prelude
public import CubicMiddleFibers

@[expose] public section
namespace Erdos41.CubicDeletionCode
open CrossingBoxes CubicComparison CubicMiddleFibers

noncomputable def slots (bad : List Nat) (m r : Nat) : List Triple :=
  family bad (fun _ => family (List.range m) (fun _ => List.range r))

noncomputable def tagged (bad : List Nat) (m r K : Nat) : List Ticket :=
  family bad (fun _ => family (List.range m) (fun _ => family (List.range r) (fun _ => List.range K)))

theorem slots_mem {bad : List Nat} {m r k a s : Nat} :
    (k,a,s)∈slots bad m r ↔ k∈bad ∧ a<m ∧ s<r := by
  simp only [slots,mem_family,List.mem_range]

theorem slots_length (bad : List Nat) (m r : Nat) : (slots bad m r).length=bad.length*(m*r) := by
  apply length_family
  intro k hk
  simpa only [List.length_range] using length_family (List.range m) (fun _ => List.range r) r
    (fun _ _ => List.length_range)

theorem tagged_mem {bad : List Nat} {m r K k a s d : Nat} :
    (k,a,s,d)∈tagged bad m r K ↔ k∈bad ∧ a<m ∧ s<r ∧ d<K := by
  simp only [tagged,mem_family,List.mem_range]

theorem tagged_length (bad : List Nat) (m r K : Nat) :
    (tagged bad m r K).length=bad.length*(m*(r*K)) := by
  change (family bad (fun _ => slots (List.range m) r K)).length=_
  apply length_family
  intro k hk
  simpa only [List.length_range] using slots_length (List.range m) r K

theorem injection {α β : Type} (xs : List α) (ys : List β) (code : α → β)
    (nd : xs.Nodup) (covers : ∀x,x∈xs → code x∈ys)
    (one : ∀x y,x∈xs → y∈xs → code x=code y → x=y) : xs.length≤ys.length := by
  classical
  have unique : (xs.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y hx hy ne eq
    exact ne (one x y hx hy eq)
  have sub : xs.map code ⊆ ys := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact covers x hx
  simpa only [List.length_map] using unique.length_le_of_subset sub

def first (m : Nat) (t : Triple) := m+t.1
def second (m : Nat) (t : Triple) := 2*m+t.2.1
noncomputable def third (A : Nat → Prop) (h m : Nat) (t : Triple) :=
  stop A h m t.1 t.2.1+t.2.2

theorem first_count (bad : List Nat) (m r : Nat) (xs : List Triple) (nd : xs.Nodup)
    (box_ : ∀t,t∈xs → t∈box m r) (lost : ∀t,t∈xs → first m t∈bad) :
    xs.length≤bad.length*(m*r) := by
  let code := fun t : Triple => (first m t,t.2.1,t.2.2)
  rw [←slots_length]
  apply injection xs (slots bad m r) code nd
  · intro ⟨a,b,s⟩ ht
    obtain ⟨_,bm,sr⟩ := mem_box.mp (box_ _ ht)
    exact slots_mem.mpr ⟨lost _ ht,bm,sr⟩
  · intro ⟨a,b,s⟩ ⟨c,d,t⟩ _ _ eq
    change (m+a,b,s)=(m+c,d,t) at eq
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    dsimp only at x y
    obtain rfl : a=c := by omega
    rw [y]

theorem second_count (bad : List Nat) (m r : Nat) (xs : List Triple) (nd : xs.Nodup)
    (box_ : ∀t,t∈xs → t∈box m r) (lost : ∀t,t∈xs → second m t∈bad) :
    xs.length≤bad.length*(m*r) := by
  let code := fun t : Triple => (second m t,t.1,t.2.2)
  rw [←slots_length]
  apply injection xs (slots bad m r) code nd
  · intro ⟨a,b,s⟩ ht
    obtain ⟨am,_,sr⟩ := mem_box.mp (box_ _ ht)
    exact slots_mem.mpr ⟨lost _ ht,am,sr⟩
  · intro ⟨a,b,s⟩ ⟨c,d,t⟩ _ _ eq
    change (2*m+b,a,s)=(2*m+d,c,t) at eq
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    dsimp only at x y
    obtain rfl : b=d := by omega
    cases y
    rfl

theorem third_count (A : Nat → Prop) (bad : List Nat) {h m : Nat} (hp : 0<h) (mp : 0<m)
    (r : Nat) (xs : List Triple) (nd : xs.Nodup) (box_ : ∀t,t∈xs → t∈box m r)
    (lost : ∀t,t∈xs → third A h m t∈bad) : xs.length≤bad.length*(m*(r*(36*G h+1))) := by
  let K := 36*G h+1
  let code := fun t : Triple => (third A h m t,t.1,t.2.2,t.2.1%K)
  rw [←tagged_length]
  apply injection xs (tagged bad m r K) code nd
  · intro ⟨a,b,s⟩ ht
    obtain ⟨am,_,sr⟩ := mem_box.mp (box_ _ ht)
    exact tagged_mem.mpr ⟨lost _ ht,am,sr,Nat.mod_lt _ (Nat.succ_pos _)⟩
  · intro ⟨a,b,s⟩ ⟨c,d,t⟩ hx hy eq
    obtain ⟨am,bm,_⟩ := mem_box.mp (box_ _ hx)
    obtain ⟨_,dm,_⟩ := mem_box.mp (box_ _ hy)
    change (stop A h m a b+s,a,s,b%K)=(stop A h m c d+t,c,t,d%K) at eq
    have fst := congrArg Prod.fst eq
    have snd := congrArg Prod.snd eq
    dsimp only at fst snd
    have ac := congrArg Prod.fst snd
    have rest := congrArg Prod.snd snd
    have st := congrArg Prod.fst rest
    have tag := congrArg Prod.snd rest
    dsimp only at ac st tag
    subst c; subst t
    have same : stop A h m a b=stop A h m a d := by omega
    have eqb := residue A hp mp am bm dm same tag
    subst d
    rfl

end Erdos41.CubicDeletionCode
#print axioms Erdos41.CubicDeletionCode.first_count
#print axioms Erdos41.CubicDeletionCode.second_count
#print axioms Erdos41.CubicDeletionCode.third_count
