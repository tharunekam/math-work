prelude
import TwoLiftAllocation
import Init.Data.List.Erase
import Init.Data.List.Lemmas
import Init.Omega
import Init.RCases

namespace Erdos39.LiftedInventory

/-- Remove precisely the selected residue classes from a future-stage inventory. -/
def dropClasses (free : List Nat) : List Nat → List Nat
  | [] => free
  | a :: cs => dropClasses (free.erase a) cs

theorem drop_spec (free cs : List Nat) (hf : free.Nodup) (hc : cs.Nodup)
    (hsub : ∀ x ∈ cs, x ∈ free) :
    (dropClasses free cs).Nodup ∧ (dropClasses free cs).length+cs.length=free.length ∧
    ∀ x, x ∈ dropClasses free cs ↔ x ∈ free ∧ x ∉ cs := by
  induction cs generalizing free with
  | nil => exact ⟨hf,rfl,fun x => by simp [dropClasses]⟩
  | cons a cs ih =>
    obtain ⟨ha, hcs⟩ := List.nodup_cons.mp hc
    have hmem := hsub a (List.Mem.head _)
    have hlen := List.length_erase_of_mem hmem
    have hsub' (x : Nat) (hx : x ∈ cs) : x ∈ free.erase a := by
      apply hf.mem_erase_iff.mpr
      exact ⟨fun h => ha (h ▸ hx),hsub x (List.mem_cons_of_mem a hx)⟩
    obtain ⟨snd,slen,smem⟩ := ih (free.erase a) (List.Nodup.erase a hf) hcs hsub'
    refine ⟨snd,?_,?_⟩
    · change (dropClasses (free.erase a) cs).length + (cs.length+1) = free.length
      have hpos : 0<free.length := List.length_pos_of_mem hmem
      omega
    · intro x
      change x ∈ dropClasses (free.erase a) cs ↔ _
      rw [smem, hf.mem_erase_iff]
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩

private theorem map_nodup_on (f : Nat → Nat) (xs : List Nat) (hnd : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a=f b → a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hnd
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      exact hx (hinj y (List.mem_cons_of_mem x hy) x (List.Mem.head _) he ▸ hy)
    · exact ih hxs fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)

/-- A list of eligible physical ranks in an arc consumes exactly one free
class per rank. Future stages retain precisely the previously unused classes. -/
theorem allocate {p : Nat} {u : Int} {free ranks : List Nat}
    (hp : 0<p) (hodd : (p:Int)%2=1) (hf : free.Nodup) (hr : ranks.Nodup)
    (hbound : ∀ i ∈ ranks, i<2*p)
    (hdigit : ∀ i ∈ ranks, TwoLiftGap.low p u i < (p:Int))
    (havail : ∀ i ∈ ranks, i%p ∈ free) :
    let cs := ranks.map (· % p)
    let remaining := dropClasses free cs
    remaining.Nodup ∧ remaining.length+ranks.length=free.length ∧
      ∀ x, x ∈ remaining ↔ x ∈ free ∧ ∀ i ∈ ranks, i%p ≠ x := by
  let f := fun i : Nat => i%p
  have hclasses : (ranks.map f).Nodup := by
    apply map_nodup_on _ _ hr
    intro a ha b hb he
    have h₁ := hbound a ha
    have h₂ := hbound b hb
    have eqmod : (a:Int)%(p:Int)=(b:Int)%(p:Int) := by
      rw [Int.ofNat_mod_ofNat,Int.ofNat_mod_ofNat]
      exact congrArg (fun v : Nat => (v:Int)) he
    have heq := TwoLiftGap.unique_lift (p:=(p:Int)) (u:=u) (i:=(a:Int)) (a:=(b:Int))
      (by omega) hodd (by omega) (by omega) (by omega) (by omega) (hdigit a ha) (hdigit b hb) eqmod
    omega
  have hsub (x : Nat) (hx : x ∈ ranks.map f) : x ∈ free := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact havail i hi
  obtain ⟨hn,hlen,hmem⟩ := drop_spec free (ranks.map f) hf hclasses hsub
  refine ⟨hn, by simpa only [List.length_map] using hlen,?_⟩
  intro x
  rw [hmem]
  constructor
  · intro ⟨hx,h⟩
    exact ⟨hx,fun i hi e => h (List.mem_map.mpr ⟨i,hi,e⟩)⟩
  · intro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro hm
    obtain ⟨i,hi,e⟩ := List.mem_map.mp hm
    exact h i hi e

end Erdos39.LiftedInventory
