import Regular14EqualityField
import Regular14EqualityTable

namespace Erdos132.RegularFourteenEqualityTransfer

open RegularFourteenEqualityField RegularFourteenEqualityTable
open scoped Classical

private theorem excess {α : Type} [DecidableEq α] (xs : List α) (f : α → ℝ) (D : Finset ℝ)
    (many : enough xs=true) (image : ∀ x∈xs,f x∈D)
    (sep : ∀ x∈xs,∀ y∈xs,f x=f y → x=y) : 14<D.card := by
  classical
  obtain ⟨nd,count⟩ := of_decide_eq_true many
  let L := xs.eraseDups.toFinset
  have input {x : α} (hx : x∈L) : x∈xs := List.mem_eraseDups.mp (List.mem_toFinset.mp hx)
  have inject : Set.InjOn f (↑L : Set α) := fun x hx y hy eq => sep x (input hx) y (input hy) eq
  have sub : L.image f⊆D := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact image x (input hx)
  have bc := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inject,show L=xs.eraseDups.toFinset from rfl,
      List.toFinset_card_of_nodup nd] at bc
  omega

private theorem pair_ok {α : Type} (xs : List α) (p : α → α → Bool) (all : pairTest xs p=true)
    {x y : α} (hx : x∈xs) (hy : y∈xs) : p x y=true :=
  List.all_eq_true.mp (List.all_eq_true.mp all x hx) y hy

def Classified (T h b : ℝ) (v key : ℕ) :=
  ∃i : ℕ,i<9 ∧ allowed v key i=true ∧ b=atValue T h (solutions[i]!)

private theorem linear_case {T h b : ℝ} (root : T^3-T^2-2*T+1=0) (square : h^2=2+T)
    {v key : Nat} {q d u den : Elem} {s : Triple} (listed : (s,key)∈triples.zip keys)
    (incl : ∀ x∈listAt q d v s,x∈pool q d v) (D : Finset ℝ) (cap : D.card≤14)
    (observed : ∀x∈listAt q d v s,evaluate T h b x∈D) (nz : enorm den≠0)
    (relation : b*atValue T h den=atValue T h u) (ok : checkLinear v q d u den=true) :
    Classified T h b v key := by
  classical
  have denNZ := at_ne_zero root square nz
  obtain ⟨sep,all⟩ := Bool.and_eq_true_iff.mp ok
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all (s,key) listed) with actual|many
  · obtain ⟨i,hi,good⟩ := List.any_eq_true.mp actual
    obtain ⟨usable,equation⟩ := Bool.and_eq_true_iff.mp good
    refine ⟨i,List.mem_range.mp hi,usable,?_⟩
    apply mul_right_cancel₀ denNZ
    rw [relation,of_decide_eq_true equation,at_mul root square,mul_comm]
  · let f := numerator u den
    let L := (listAt q d v s).map f
    let P := (pool q d v).map f
    let E := D.image (fun x => atValue T h den*x)
    have link {x : Elem} (hx : x∈L) : x∈P := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨y,incl y hy,rfl⟩
    have existsValue (x : Elem) (hx : x∈L) : atValue T h x∈E := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact Finset.mem_image.mpr ⟨_,observed y hy,(numerator_sound root square relation y).symm⟩
    have inj (x : Elem) (hx : x∈L) (y : Elem) (hy : y∈L) (eq : atValue T h x=atValue T h y) : x=y := by
      rcases of_decide_eq_true (pair_ok P _ sep (link hx) (link hy)) with e|good
      · exact e
      · exact False.elim (at_ne_zero root square good (by rw [at_sub,eq,sub_self]))
    have hi := excess L (atValue T h) E many existsValue inj
    have lim : E.card≤D.card := Finset.card_image_le
    omega

private theorem factor_case {T h b : ℝ} (root : T^3-T^2-2*T+1=0) (square : h^2=2+T)
    {v key : Nat} {q d : Elem} (rel : b^2=atValue T h q*b+atValue T h d)
    (s : Triple) (listed : (s,key)∈triples.zip keys)
    (incl : ∀ x∈listAt q d v s,x∈pool q d v) (D : Finset ℝ) (cap : D.card≤14)
    (observed : ∀x∈listAt q d v s,evaluate T h b x∈D) (record : Form)
    (checked : factored v q d record=true) : Classified T h b v key := by
  have unpacked : (resultant q d record=econst 0 ∧ enorm record.2≠0) ∧
      checkLinear v q d (eneg record.1) record.2=true ∧
      checkLinear v q d (eadd (emul q record.2) record.1) record.2=true := by
    simpa only [factored,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked
  obtain ⟨⟨zero,nz⟩,l,r⟩ := unpacked
  rcases split root square rel zero with e|e
  · exact linear_case root square listed incl D cap observed nz e l
  · exact linear_case root square listed incl D cap observed nz e r

theorem classified {T h b : ℝ} (root : T^3-T^2-2*T+1=0) (square : h^2=2+T)
    (v k j : Nat) (rel : b^2=atValue T h (lbl v k)*b+atValue T h (coeff j))
    (s : Triple) (key : Nat) (listed : (s,key)∈triples.zip keys) (member : s∈triples)
    (incl : ∀x∈listAt (lbl v k) (coeff j) v s,x∈pool (lbl v k) (coeff j) v)
    (D : Finset ℝ) (cap : D.card≤14)
    (observed : ∀x∈listAt (lbl v k) (coeff j) v s,evaluate T h b x∈D)
    (checked : check v k j=true) : Classified T h b v key := by
  classical
  let q := lbl v k
  let d := coeff j
  cases e : seed v k j with
  | known i =>
    apply factor_case root square rel s listed incl D cap observed (eneg (solutions[i]!),econst 1)
    simpa only [check,e] using checked
  | pair i l =>
    apply factor_case root square rel s listed incl D cap observed (diff (pool q d v)[i]! (pool q d v)[l]!)
    simpa only [check,e] using checked
  | plain =>
    have ok : checkPlain v q d=true := by simpa only [check,e] using checked
    obtain ⟨sep,many⟩ := Bool.and_eq_true_iff.mp ok
    have enoughSites := List.all_eq_true.mp many s member
    let xs := listAt q d v s
    have inj (x : Form) (hx : x∈xs) (y : Form) (hy : y∈xs)
        (eq : evaluate T h b x=evaluate T h b y) : x=y := by
      rcases of_decide_eq_true (pair_ok (pool q d v) _ sep (incl x hx) (incl y hy)) with same|ok
      · exact same
      · exact False.elim (no_match root square rel ok eq)
    have imposs := excess xs (evaluate T h b) D enoughSites observed inj
    omega

#print axioms classified

end Erdos132.RegularFourteenEqualityTransfer
