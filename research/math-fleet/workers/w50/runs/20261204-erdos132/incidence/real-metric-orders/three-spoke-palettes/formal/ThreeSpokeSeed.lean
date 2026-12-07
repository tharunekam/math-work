import ThreeSpokeBinding

namespace Erdos132.ThreeSpokeScreen
open Erdos132.ThreeSpokeProfiles Erdos132.ThreeSpokePolynomial

structure Bank where
  shape : Shape
  i : Code
  j : Code
  a : ℤ
  deriving DecidableEq

def Bank.hit (b : Bank) := hitTest b.shape b.i b.j b.a
def Bank.pairs (b : Bank) := pairList b.shape b.i b.j b.a
def Bank.external (b : Bank) := outsideList b.shape b.i b.j b.a
def Bank.den (b : Bank) := sep b.shape b.i b.j
def Bank.Real (b : Bank) (t : ℝ) := RealBank b.shape b.i b.j b.a t

def blank (e : E) : Bool := (strip (compile e)).isEmpty
def possible (test : E→Bool) (L : List E) : Bool := L.any test

def screen (b : Bank) (test : E→Bool) : Bool :=
  weak b.i b.j (fun p=>test (b.hit p))
    (fun p q=>possible test (b.pairs p q)) (fun p q=>possible test (b.external p q))

def genericCodes (b : Bank) := codes.filter (fun p=>blank (b.hit p))

def seeds (b : Bank) : List E :=
  (codes.map b.hit ++ (genericCodes b).flatMap (fun p=>
    (genericCodes b).flatMap (fun q=>b.pairs p q))).filter (fun e=> !blank e)

theorem necessary_weaken_on {i j : Code} {v v' : Code→Prop}
    {e c e' c' : Code→Code→Prop} (h : Necessary i j v e c)
    (fv : ∀p,v p→v' p) (fe : ∀p q,v p→v q→e p q→e' p q)
    (fc : ∀p q,v p→v q→c p q→c' p q) : Necessary i j v' e' c' := by
  refine ⟨fv _ h.first,fv _ h.second,?_,?_⟩
  · obtain ⟨C,sz,inp,p,hp,q,hq,r,hr,pq,pr,qr,e₁,e₂,e₃⟩ := h.common
    refine ⟨C,sz,?_,p,hp,q,hq,r,hr,pq,pr,qr,
      fe _ _ (inp _ hp).1 (inp _ hq).1 e₁,fe _ _ (inp _ hp).1 (inp _ hr).1 e₂,
      fe _ _ (inp _ hq).1 (inp _ hr).1 e₃⟩
    intro w hw
    obtain ⟨yes,wi,wj,l,r⟩ := inp _ hw
    exact ⟨fv _ yes,wi,wj,fe _ _ h.first yes l,fe _ _ h.second yes r⟩
  · obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr,e₁,e₂,e₃⟩ := h.external
    exact ⟨p,q,r,fv _ hp,fv _ hq,fv _ hr,pq,pr,qr,fc _ _ hp hq e₁,
      fc _ _ hp hr e₂,fc _ _ hq hr e₃⟩

theorem generic_or_seed (b : Bank) (t : ℝ) (real : b.Real t) :
    screen b blank=true ∨ ∃e∈seeds b,e.atReal t=0 := by
  classical
  by_cases yes : ∃e∈seeds b,e.atReal t=0
  · exact Or.inr yes
  left
  have no (e : E) (mem : e∈codes.map b.hit ++ (genericCodes b).flatMap
      (fun p=>(genericCodes b).flatMap (fun q=>b.pairs p q))) (root : e.atReal t=0) :
      blank e=true := by
    cases h : blank e with
    | true => rfl
    | false =>
      exact False.elim (yes ⟨e,List.mem_filter.mpr ⟨mem,by simp [h]⟩,root⟩)
  have vh (p : Code) (root : (b.hit p).atReal t=0) : blank (b.hit p)=true :=
    no _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,mem_codes p,rfl⟩)) root
  have liftTest (p q : Code) (vp : (b.hit p).atReal t=0) (vq : (b.hit q).atReal t=0)
      (e : E) (mem : e∈b.pairs p q) (zero : e.atReal t=0) : blank e=true := by
    have hp : p∈genericCodes b := List.mem_filter.mpr ⟨mem_codes p,vh p vp⟩
    have hq : q∈genericCodes b := List.mem_filter.mpr ⟨mem_codes q,vh q vq⟩
    exact no e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,
      List.mem_flatMap.mpr ⟨q,hq,mem⟩⟩)) zero
  apply weak_true
  apply necessary_weaken_on real vh
  · intro p q hp hq h
    obtain ⟨e,he,z⟩ := h
    exact List.any_eq_true.mpr ⟨e,he,liftTest p q hp hq e he z⟩
  · intro p q hp hq h
    obtain ⟨e,he,z⟩ := h
    exact List.any_eq_true.mpr ⟨e,he,liftTest p q hp hq e (List.mem_append_right _ he) z⟩

theorem active_screen (b : Bank) (t : ℝ) (real : b.Real t) (f : Tape)
    (hf : value t f=0) : screen b (could f)=true := by
  have lift (L : List E) (v : RealTest t L) : possible (could f) L=true := by
    obtain ⟨e,he,z⟩ := v
    exact List.any_eq_true.mpr ⟨e,he,zero_could hf z⟩
  exact weak_true _ _ _ (necessary_weaken real (fun _ z=>zero_could hf z)
    (fun _ _ z=>lift _ z) (fun _ _ z=>lift _ z))

#print axioms generic_or_seed
#print axioms active_screen
end Erdos132.ThreeSpokeScreen
