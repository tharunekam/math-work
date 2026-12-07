import SweepNormal
import OrderedLineSweep

namespace Erdos132.SharpCircleExceptions
open Finset
open scoped Classical
open Erdos132.DiskBoundaryOrder (Vec dot sq)
open Erdos132.TightCircleSides (cross many_on_one_side)
open Erdos132.SweepNormal (turn normal)

private theorem square_positive {g x : Vec} (ne : dot g x≠0) : 0<sq g := by
  by_cases first : g.1=0
  · have second : g.2≠0 := fun z=>ne (by simp [dot,first,z])
    dsimp [sq,dot]
    have h : 0<g.2*g.2 := by simpa only [pow_two] using sq_pos_of_ne_zero second
    nlinarith only [h,mul_self_nonneg g.1]
  · dsimp [sq,dot]
    exact add_pos_of_pos_of_nonneg (by simpa only [pow_two] using sq_pos_of_ne_zero first) (mul_self_nonneg _)

private theorem enumerated {X : Finset Vec} {m : ℕ} (e : Fin m≃↥X)
    (p : Vec→Prop) [DecidablePred p] :
    ((univ : Finset (Fin m)).filter (fun i=>p (e i))).card=(X.filter p).card := by
  classical
  let f (i : Fin m) : Vec := (e i).val
  have inj : Function.Injective f := fun _ _ eq=>e.injective (Subtype.ext eq)
  have eq : ((univ : Finset (Fin m)).filter (fun i=>p (e i))).image f=X.filter p := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(e i).property,(mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨inX,px⟩ := mem_filter.mp h
      obtain ⟨i,hi⟩ := e.surjective (⟨x,inX⟩:↥X)
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa only [hi] using px
      · exact congrArg Subtype.val hi
  rw [←eq,card_image_of_injective _ inj]

/-- A finite set on a common Euclidean circle has at most 2(k+1) sites
tight for individual positive halfplanes omitting at most k points. -/
theorem circle_tight_card (X Y : Finset Vec) (sub : Y⊆X) (r : ℝ)
    (onCircle : ∀x∈X,sq x=r) (k : ℕ)
    (constraints : ∀y∈Y,∃q t,0<t ∧ dot q y=t ∧
      (X.filter (fun x=>dot q x<t)).card≤k) : Y.card≤2*(k+1) := by
  classical
  by_cases nonempty : Y.Nonempty
  · obtain ⟨z,zy⟩ := nonempty
    obtain ⟨q,t,tpos,first,few⟩ := constraints z zy
    have nonzero : dot q z≠0 := by rw [first]; exact tpos.ne'
    have rev : dot z q≠0 := by
      rwa [show dot z q=dot q z by dsimp [dot]; ring]
    have rp : 0<r := (square_positive rev).trans_eq (onCircle z (sub zy))
    obtain ⟨g,nz,pos⟩ := normal X q (square_positive nonzero)
      (fun x hx=>rp.trans_eq (onCircle x hx).symm)
    have gp := square_positive (nz z (sub zy))
    let m := X.card
    let base : Fin m≃↥X := (Finset.equivFinOfCardEq (s:=X) rfl).symm
    let slope (x : Vec) := dot (turn g) x/dot g x
    let raw (i : Fin m) := slope (base i)
    let e : Fin m≃↥X := (Tuple.sort raw).trans base
    let f (i : Fin m) : Vec := (e i).val
    let a (i : Fin m) := slope (f i)
    let b (i : Fin m) := dot g (f i)
    let E := (univ : Finset (Fin m)).filter (fun i=>f i∈Y)
    have order : Monotone a := Tuple.monotone_sort raw
    have bn (i : Fin m) : b i≠0 := nz _ (e i).property
    have init : ((univ : Finset (Fin m)).filter (fun i=>b i<0)).card≤k+1 := by
      change ((univ : Finset (Fin m)).filter (fun i=>dot g (e i)<0)).card≤k+1
      rw [enumerated e (fun x=>dot g x<0)]
      have incl : X.filter (fun x=>dot g x<0)⊆X.filter (fun x=>dot q x<t) := by
        intro x hx
        obtain ⟨xX,neg⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨xX,?_⟩
        by_contra! ge
        exact (pos x xX (tpos.trans_le ge)).not_gt neg
      exact (card_le_card incl).trans (few.trans (Nat.le_succ _))
    have marked (i : Fin m) (hi : i∈E) :
        ∃w : ℝ,m-(k+1)≤((univ : Finset (Fin m)).filter
          (fun j=>0<w*((a j-a i)*b j))).card := by
      have yi := (mem_filter.mp hi).2
      obtain ⟨v,u,up,tight,small⟩ := constraints (f i) yi
      have many := many_on_one_side X k up tight
        (fun x hx=>(onCircle _ (sub yi)).trans (onCircle x hx).symm) small
      let G := X.filter (fun x=>0<cross (f i) v*cross (f i) x)
      change X.card≤k+1+G.card at many
      let w := cross (f i) v*b i
      refine ⟨w,?_⟩
      have cancel (j : Fin m) : a j*b j=dot (turn g) (f j) := div_mul_cancel₀ _ (bn j)
      have id (j : Fin m) : ((a j-a i)*b j)*b i=sq g*cross (f i) (f j) := by
        calc
          _=(a j*b j)*b i-(a i*b i)*b j := by ring
          _=_ := by rw [cancel,cancel]; dsimp [b,cross,turn,sq,dot]; ring
      have incl : (univ : Finset (Fin m)).filter (fun j=>0<cross (f i) v*cross (f i) (f j))⊆
          univ.filter (fun j=>0<w*((a j-a i)*b j)) := by
        intro j hj
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        have eq : w*((a j-a i)*b j)=sq g*(cross (f i) v*cross (f i) (f j)) := by
          calc
            _=cross (f i) v*(((a j-a i)*b j)*b i) := by dsimp [w]; ring
            _=_ := by rw [id]; ring
        rw [eq]
        exact mul_pos gp (mem_filter.mp hj).2
      have cnt := card_le_card incl
      have eq := enumerated e (fun x=>0<cross (f i) v*cross (f i) x)
      change ((univ : Finset (Fin m)).filter (fun j=>0<cross (f i) v*cross (f i) (f j))).card=G.card at eq
      rw [eq] at cnt
      change X.card-(k+1)≤_
      omega
    have main := Erdos132.OrderedLineSweep.sorted_bound a b order bn E init marked
    have count := enumerated e (fun x=>x∈Y)
    have same : X.filter (fun x=>x∈Y)=Y := by ext x; simp only [mem_filter]; exact ⟨And.right,fun h=>⟨sub h,h⟩⟩
    change E.card=(X.filter (fun x=>x∈Y)).card at count
    rwa [count,same] at main
  · rw [not_nonempty_iff_eq_empty.mp nonempty]
    simp

end Erdos132.SharpCircleExceptions
#print axioms Erdos132.SharpCircleExceptions.circle_tight_card
