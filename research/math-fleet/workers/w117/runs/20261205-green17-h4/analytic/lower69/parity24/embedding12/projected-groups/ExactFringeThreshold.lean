import BoundaryMeaning
import AdjacentThreshold

/-! The universal first-eight and last-eight red-count threshold, with witnesses at every smaller positive length. -/
namespace Green17FirstZero.Boundary
open Green17Embed12.Catalogue

def DiameterRule (k d : Nat) := ∀n (g : Nat → Bool),
  FreeAt n g 2 true → FreeAt n g 16 false → Green17FirstZero.population g n≤k →
  ∀a b : Nat,a≤b → b<n → g a=true → g b=true → b≤a+d

def Fringe (n : Nat) (g : Nat → Bool) :=
  ∃a b : Nat,a<n ∧ a<8 ∧ b<n ∧ n≤b+8 ∧ g a=true ∧ g b=true

private theorem shift_free {n w s m : Nat} {color : Bool} {g : Nat → Bool}
    (fit : s+w≤n) (free : FreeAt n g m color) : FreeAt w (fun i=>g (s+i)) m color := by
  intro a d dp room mono
  apply free (s+a) d dp (by omega)
  intro j
  simpa only [Nat.add_assoc] using mono j

private theorem fringe_shift_count (g : Nat → Bool) (s w : Nat) :
    Green17FirstZero.population g (s+w)=Green17FirstZero.population g s+
      Green17FirstZero.population (fun i=>g (s+i)) w := by
  induction w with
  | zero => simp [Green17FirstZero.population]
  | succ w ih =>
    change Green17FirstZero.population g (s+w)+(if g (s+w) then 1 else 0) =
      Green17FirstZero.population g s+(Green17FirstZero.population (fun i=>g (s+i)) w+(if g (s+w) then 1 else 0))
    rw [ih,Nat.add_assoc]

theorem thirteen_from_fringes (corner : source.Unsat)
    (capEleven : DiameterRule 11 121) (capTwelve : DiameterRule 12 132)
    (n : Nat) (width : 139≤n) (g : Nat → Bool) (red : FreeAt n g 2 true)
    (blue : FreeAt n g 16 false) (fringe : Fringe n g) : 13≤Green17FirstZero.population g n := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨a,b,an,early,bn,late,ra,rb⟩:=fringe
  have apart:=capTwelve n g red blue (by omega) a b (by omega) bn ra rb
  let s:=b-138
  have fit : s+139≤n := by dsimp [s];omega
  let h:=fun i=>g (s+i)
  have hr : FreeAt 139 h 2 true := shift_free fit red
  have hb : FreeAt 139 h 16 false := shift_free fit blue
  have loc : Local h := by
    constructor
    · intro x d dp room p q r
      apply hr x d dp room
      intro i
      have smallI:=i.isLt
      have which : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
      rcases which with w|w|w <;> simp_all
    · intro x d dp room
      by_contra fail
      apply hb x d dp room
      intro j
      cases eqn:h (x+j.val*d) with
      | false => rfl
      | true => exact False.elim (fail ⟨j.val,j.isLt,eqn⟩)
  have aBound : s≤a := by dsimp [s];omega
  have bBound : s≤b := by dsimp [s];omega
  have ea : a-s<8 := by omega
  have lb : 131≤b-s := by dsimp [s];omega
  have ub : b-s<139 := by dsimp [s];omega
  have p : h (a-s)=true := by simpa only [h,show s+(a-s)=a by omega] using ra
  have q : h (b-s)=true := by simpa only [h,show s+(b-s)=b by omega] using rb
  have limit:=monotone_population g fit
  rw [fringe_shift_count g s 139] at limit
  have exactCount : Green17FirstZero.population h 139=12 := by
    by_contra unequal
    have hi : Green17FirstZero.population h 139≤11 := by
      change Green17FirstZero.population (fun i=>g (s+i)) 139≤11
      dsimp [h] at unequal
      omega
    have close:=capEleven 139 h hr hb hi (a-s) (b-s) (by omega) ub p q
    omega
  have shape:=corner_shape corner h loc exactCount ⟨a-s,by omega,p⟩ ⟨b-s,lb,ub,q⟩
  have mem : a-s∈points := of_decide_eq_true ((shape (a-s) (by omega)).symm.trans p)
  simp [points] at mem
  omega

def mainPattern (i : Nat) : Bool := ([7,23,32,45,46,62,75,84,91,108,113,130] : List Nat).contains i
def specialPattern (i : Nat) : Bool := ([7,22,29,45,56,58,75,84,95,97,114,129] : List Nat).contains i
def basis (n : Nat) := if n=123 then specialPattern else mainPattern
def offsets : Array Nat := #[0,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,17,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,5,4,3,2,1,0,0,0,0,0,0,0,0,0,21,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,5,4,3,2,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,16,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,16,7,7,6,5,4,3,2,1,0,0,0,0,0,0,0,0]
def offset (n : Nat) := offsets[n]?.getD 0
def model (n i : Nat) := basis n (offset n+i)
def leftHit (n : Nat) := (List.range n).any fun i=>decide (i<8) && model n i
def rightHit (n : Nat) := (List.range n).any fun i=>decide (n≤i+8) && model n i
def validN (n : Nat) := (decide (offset n+n≤139) && leftHit n) &&
  (rightHit n && decide (Green17FirstZero.population (model n) n≤12))

set_option maxHeartbeats 0 in
private theorem all_witnesses : (List.range 138).all (fun j=>validN (j+1))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem bases_safe :
    (FreeAt 139 mainPattern 2 true ∧ FreeAt 139 mainPattern 16 false) ∧
    (FreeAt 139 specialPattern 2 true ∧ FreeAt 139 specialPattern 16 false) :=
  ⟨⟨scan_free (by decide) (by decide +kernel),scan_free (by decide) (by decide +kernel)⟩,
   ⟨scan_free (by decide) (by decide +kernel),scan_free (by decide) (by decide +kernel)⟩⟩

theorem smaller (n : Nat) (pos : 0<n) (fit : n<139) :
    FreeAt n (model n) 2 true ∧ FreeAt n (model n) 16 false ∧
    Fringe n (model n) ∧ Green17FirstZero.population (model n) n≤12 := by
  have h:=List.all_eq_true.mp all_witnesses (n-1) (List.mem_range.mpr (by omega))
  rw [show n-1+1=n by omega] at h
  rcases Bool.and_eq_true.mp h with ⟨l,r⟩
  rcases Bool.and_eq_true.mp l with ⟨space,l⟩
  rcases Bool.and_eq_true.mp r with ⟨r,count⟩
  obtain ⟨a,am,ar⟩:=List.any_eq_true.mp l
  obtain ⟨b,bm,br⟩:=List.any_eq_true.mp r
  have ar':=Bool.and_eq_true.mp ar
  have br':=Bool.and_eq_true.mp br
  have geom : FreeAt 139 (basis n) 2 true ∧ FreeAt 139 (basis n) 16 false := by
    unfold basis
    split
    · exact bases_safe.2
    · exact bases_safe.1
  exact ⟨shift_free (of_decide_eq_true space) geom.1,shift_free (of_decide_eq_true space) geom.2,
    ⟨a,b,List.mem_range.mp am,of_decide_eq_true ar'.1,List.mem_range.mp bm,of_decide_eq_true br'.1,ar'.2,br'.2⟩,
    of_decide_eq_true count⟩

def ForcesFringeThirteen (n : Nat) := ∀g : Nat → Bool,FreeAt n g 2 true → FreeAt n g 16 false →
    Fringe n g → 13≤Green17FirstZero.population g n

theorem exact_fringe_threshold (corner : source.Unsat)
    (capEleven : DiameterRule 11 121) (capTwelve : DiameterRule 12 132) (n : Nat) :
    ForcesFringeThirteen n ↔ n=0 ∨ 139≤n := by
  constructor
  · intro bound
    by_contra failed
    have pos : 0<n := by omega
    have fit : n<139 := by omega
    obtain ⟨r,b,h,small⟩:=smaller n pos fit
    have large:=bound (model n) r b h
    omega
  · rintro (rfl|large)
    · intro g red blue fringe
      obtain ⟨a,_,impossible,_⟩:=fringe
      omega
    · exact thirteen_from_fringes corner capEleven capTwelve n large

#print axioms smaller
#print axioms exact_fringe_threshold
end Green17FirstZero.Boundary
