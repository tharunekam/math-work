import StarRawTables
import StarChartCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace E19Star.Raw
open E19Enum EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore EFL11.MaskPalette

private theorem point_value {v : Nat} (h : v < 11) : (pointOf v).val = v :=
  Nat.mod_eq_of_lt h

private theorem lab_value (labels : List Nat) {v : Nat} (h : v < 11) :
    (lab labels (pointOf v)).val = ell labels v := by
  change (labels[(pointOf v).val]?.getD 0)%11 = _
  rw [point_value h]
  rfl

private theorem bit_key {v : Nat} (hv : v < 11) (c : Point) :
    bit v c.val = 2 ^ key (pointOf v) c := by
  simp [bit, key, point_value hv, Nat.shiftLeft_eq]

private theorem bit_pair (labels : List Nat) {a b : Nat} (ha : a<11) (hb : b<11) :
    bit a ((ell labels a + ell labels b)%11) =
      2 ^ key (pointOf a) (lab labels (pointOf a) + lab labels (pointOf b)) := by
  have eq : ((lab labels (pointOf a) + lab labels (pointOf b)) : Point).val =
      (ell labels a + ell labels b)%11 := by
    change ((lab labels (pointOf a)).val + (lab labels (pointOf b)).val)%11 = _
    rw [lab_value labels ha, lab_value labels hb]
  rw [← eq]
  exact bit_key ha _

theorem use_correct {i : Nat} (hi : i < 165) (c : Point) :
    use i c.val = useMask (i,c) := by
  obtain ⟨data,ha,hb,hc⟩ := xyz_link hi
  rcases hx : xyz i with ⟨a,b,d⟩
  have hd := data.symm.trans hx
  simp only [hx] at ha hb hc
  simp [use,hx,useMask,verts,hd,bits,unionWith,bit_key ha,bit_key hb,bit_key hc]

theorem edges_correct (labels : List Nat) {i : Nat} (hi : i < 165) (c : Point) :
    edges labels i = edgeMask labels (i,c) := by
  obtain ⟨data,ha,hb,hc⟩ := xyz_link hi
  rcases hx : xyz i with ⟨a,b,d⟩
  have hd := data.symm.trans hx
  simp only [hx] at ha hb hc
  have ba := bit_pair labels hb ha
  have da := bit_pair labels hc ha
  have db := bit_pair labels hc hb
  rw [Nat.add_comm (ell labels b) (ell labels a)] at ba
  rw [Nat.add_comm (ell labels d) (ell labels a)] at da
  rw [Nat.add_comm (ell labels d) (ell labels b)] at db
  simp [edges,hx,edgeMask,links,hd,bits,unionWith,
    bit_pair labels ha hb,ba,bit_pair labels ha hc,da,bit_pair labels hb hc,db]

theorem self_correct (labels : List Nat) : self labels = selfMask labels := by
  have aux (xs : List Nat) (bound : ∀ v∈xs, v<11) :
      xs.foldr (fun v m => bit v ((ell labels v+ell labels v)%11) ||| m) 0 =
        bits (xs.map (fun v => key (pointOf v) (lab labels (pointOf v)+lab labels (pointOf v)))) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ha := bound a List.mem_cons_self
      have ht := ih (fun v hv => bound v (List.mem_cons_of_mem _ hv))
      change (bit a ((ell labels a + ell labels a)%11) ||| _) = (2 ^ _ ||| _)
      rw [bit_pair labels ha ha,ht]
      rfl
  exact aux _ (fun _ hx => List.mem_range.mp hx)

theorem label_sound (labels : List Nat) (h : labelOK labels = true) : orderOK labels = true := by
  apply decide_eq_true
  intro v
  apply Fin.ext
  have inv := eq_of_beq (List.all_eq_true.mp h v.val (List.mem_range.mpr v.isLt))
  change labels.idxOf ((labels[v.val]?.getD 0)%11)%11 = v.val
  exact inv

theorem arm_sound (labels : List Nat) (left right i seen available : Nat) (hi : i<45)
    (h : rawArmOK labels left right i seen available = true) :
    rowOK labels seen available (chartRow labels left right i) = true := by
  obtain ⟨ha,hb,hid⟩ := edge_bounds hi
  have hp : chosenEnd left right i < 11 := by
    unfold chosenEnd
    split
    · omega
    · split <;> omega
  let c : Point := (chartRow labels left right i).2
  have hc : c.val = (ell labels 10 + ell labels (chosenEnd left right i))%11 := by
    change ((lab labels (pointOf 10)).val + (lab labels (pointOf (chosenEnd left right i))).val)%11 = _
    rw [lab_value labels (by decide : 10<11),lab_value labels hp]
  change decide (useMask (starId i,c) &&& seen = 0 ∧
    useMask (starId i,c) &&& (available ||| edgeMask labels (starId i,c)) =
      useMask (starId i,c)) = true
  rw [← use_correct hid c,← edges_correct labels hid c,hc]
  simp only [rawArmOK,arm_link hi,Bool.and_eq_true,beq_iff_eq] at h
  exact decide_eq_true h

end E19Star.Raw
