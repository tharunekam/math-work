module
prelude
public import TranslatedRankClearance

@[expose] public section
namespace Erdos41.MovingAnnulusPacking
open CubicWindowPacking TranslatedRankClearance

structure Use where
  shell : Nat
  key : Nat
  row : Row

noncomputable def cross (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun a => ys.map fun b => (a,b)

theorem mem_cross {a : α} {b : β} {xs : List α} {ys : List β}
    (ha : a∈xs) (hb : b∈ys) : (a,b)∈cross xs ys :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem length_cross (xs : List α) (ys : List β) :
    (cross xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    change (ys.map (fun b => (x,b)) ++ cross xs ys).length=(xs.length+1)*ys.length
    rw [List.length_append,List.length_map,ih,Nat.add_mul,Nat.one_mul]
    omega

/-- If an old vertex has one natural octave index and occurs in a block
of B consecutive octaves starting at k, its index lies in [k,k+B). -/
theorem annulus_depth (k b d x : Nat) (lk : 8^k≤x) (uk : x<8^(k+b))
    (ld : 8^d≤x) (ud : x<8^(d+1)) : k≤d ∧ d<k+b := by
  constructor
  · rcases Nat.lt_or_ge d k with h|h
    · have m := Nat.pow_le_pow_right (n:=8) (by decide) (show d+1≤k from h)
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans m lk)) ud)
    · exact h
  · rcases Nat.lt_or_ge d (k+b) with h|h
    · exact h
    · have m := Nat.pow_le_pow_right (n:=8) (by decide) h
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans m ld)) uk)

private def code (lo : Int) (depth : Nat → Row → Nat) (e : Use) : Nat × Nat × Nat :=
  ((e.row.signedValue-lo).toNat,e.key,depth e.key e.row-e.shell)

private theorem equal_use (e f : Use) (k : e.shell=f.shell) (j : e.key=f.key)
    (r : e.row=f.row) : e=f := by
  obtain ⟨a,b,c⟩ := e
  obtain ⟨d,g,h⟩ := f
  change a=d at k
  change b=g at j
  change c=h at r
  cases k; cases j; cases r; rfl

/-- One common translated signed interval accounts for all target windows,
including overlapping ones. The key encodes the old-entry orientation
and geometric stage; depth is a function only of that key and true row. -/
theorem shared_column (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (entries : List Use) (lo : Int) (width keys band : Nat) (depth : Nat → Row → Nat)
    (distinct : entries.Nodup)
    (valid : ∀e∈entries,P e.row.x ∧ P e.row.y ∧ P e.row.z ∧ e.row.x≤e.row.y ∧ proper e.row)
    (label : ∀e∈entries,lo≤e.row.signedValue ∧ e.row.signedValue≤lo+(width:Nat))
    (old : ∀e∈entries,e.key<keys ∧ e.shell≤depth e.key e.row ∧ depth e.key e.row<e.shell+band) :
    entries.length≤(width+1)*(keys*band) := by
  have nd : (entries.map (code lo depth)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro e f he hf neq eq
    apply neq
    change ((e.row.signedValue-lo).toNat,e.key,depth e.key e.row-e.shell)=
      ((f.row.signedValue-lo).toNat,f.key,depth f.key f.row-f.shell) at eq
    simp only [Prod.mk.injEq] at eq
    have ce := label e he
    have cf := label f hf
    have oe := old e he
    have of' := old f hf
    have r := proper_injective P uniq e.row f.row (valid e he) (valid f hf) (by omega)
    have dp : depth e.key e.row=depth f.key f.row := by rw [eq.2.1,r]
    exact equal_use e f (by omega) eq.2.1 r
  let slots := cross (List.range (width+1)) (cross (List.range keys) (List.range band))
  have cover : (entries.map (code lo depth))⊆slots := by
    intro n hn
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
    have b := label e he
    have a := old e he
    exact mem_cross (List.mem_range.mpr (by omega))
      (mem_cross (List.mem_range.mpr a.1) (List.mem_range.mpr (by omega)))
  simpa only [slots,length_cross,List.length_range,List.length_map] using nd.length_le_of_subset cover

end Erdos41.MovingAnnulusPacking
#print axioms Erdos41.MovingAnnulusPacking.annulus_depth
#print axioms Erdos41.MovingAnnulusPacking.shared_column
