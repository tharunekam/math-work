import ThreeSpokeQuadratic

namespace Erdos132.ThreeSpokePositive
open Erdos132.ThreeSpokeProfiles Erdos132.ThreeSpokeScreen Erdos132.ThreeSpokeQuadratic
open Erdos132.PlanarGram

def ratios : List Q3 := [num 2,num 3,rat (3/2),num 4,⟨3,1⟩,⟨3,-1⟩]
def selected (t : ℝ) : Prop := ∃z∈ratios,embed z=t

theorem selected_of_allowed {t : ℝ} (h : allowed t) : selected t := by
  rcases explicit_ratios h with eq|eq|eq|eq|eq|eq
  · exact ⟨num 2,by simp [ratios],by rw [eq]; norm_num⟩
  · exact ⟨num 3,by simp [ratios],by rw [eq]; norm_num⟩
  · exact ⟨rat (3/2),by simp [ratios],by rw [eq]; norm_num⟩
  · exact ⟨num 4,by simp [ratios],by rw [eq]; norm_num⟩
  · exact ⟨⟨3,1⟩,by simp [ratios],by rw [eq]; norm_num [embed]⟩
  · exact ⟨⟨3,-1⟩,by simp [ratios],by rw [eq]; norm_num [embed] <;> ring⟩

def Eij (b : Bank) (z : Q3) := evalQ z b.den
def wgt (b : Bank) := num (b.a*b.shape.D)
def dlt (b : Bank) := num b.shape.D
def cst (b : Bank) := num b.shape.N
def li (b : Bank) (z : Q3) := evalQ z (L b.shape b.i)
def qi (b : Bank) (z : Q3) := evalQ z (Q b.shape b.i)
def ray (z : Q3) (k : Fin 3) := evalQ z (offset k)

def signedHit (b : Bank) (z : Q3) (p : Code) :=
  mixedZero (Eij b z) (wgt b) (sub (li b z) (evalQ z (L b.shape p)))
    (sub (qi b z) (evalQ z (Q b.shape p)))

def signedInner (b : Bank) (z : Q3) (p q : Code) :=
  (insideList b.shape b.i b.j b.a p q).any (fun e=>zero (evalQ z e))

def signedCross (b : Bank) (z : Q3) (p q : Code) (k : Fin 3) :=
  mixedZero (Eij b z) (wgt b)
    (sub (mul (wgt b) (sub (evalQ z (sep b.shape p q)) (qi b z))) (mul (cst b) (Eij b z)))
    (neg (mul (Eij b z) (add (li b z) (mul (dlt b) (ray z k)))))

def crossAny (b : Bank) (z : Q3) (p q : Code) :=
  (List.finRange 3).any (signedCross b z p q)

def signedScreen (b : Bank) (z : Q3) :=
  weak b.i b.j (signedHit b z)
    (fun p q => signedInner b z p q || crossAny b z p q) (crossAny b z)

def preset (quadratic : Bool) (k : Fin 3) : Q3 :=
  if quadratic then
    if k=0 then ⟨1,-1/2⟩ else if k=1 then rat (1/2) else ⟨1,1/2⟩
  else
    if k=0 then rat (1/4) else if k=1 then rat (3/4) else rat (7/4)

/-- Comparison of a physical cross-colour level with a particular algebraic value.
The positive denominator is ΔE. -/
def levelTest (b : Bank) (z : Q3) (k : Fin 3) (v : Q3) :=
  mixedZero (Eij b z) (wgt b)
    (add (mul (Eij b z) (sub (cst b) (mul (dlt b) v))) (mul (wgt b) (qi b z)))
    (mul (Eij b z) (add (li b z) (mul (dlt b) (ray z k))))

def presetPass (b : Bank) (z : Q3) (quadratic : Bool) :=
  (List.finRange 3).all (fun k=>levelTest b z k (preset quadratic k))

def positivePass (b : Bank) (z : Q3) : Bool :=
  geZero (neg (Eij b z)) || (!signedScreen b z || (presetPass b z false || presetPass b z true))

variable {o u v x y : Plane} {l B : ℝ} {b : Bank} {z : Q3}

theorem base_scale (data : Base b.shape o u v x y l B (embed z) b.i b.j b.a) :
    B^2*embed (Eij b z)=embed (wgt b) := by
  simpa [Eij,wgt,Bank.den,embed_eval] using data.scale

theorem denominator_pos (ha : (0:ℤ)<b.a)
    (data : Base b.shape o u v x y l B (embed z) b.i b.j b.a) :
    0<embed (Eij b z) := by
  have dp : (0:ℤ)<b.shape.D := det_pos _
  have w : 0<embed (wgt b) := by
    simpa [wgt] using (show (0:ℝ)<((b.a*b.shape.D:ℤ):ℝ) by exact_mod_cast mul_pos ha dp)
  have h := (base_scale data).trans_gt w
  exact pos_of_mul_pos_right h (sq_nonneg B)

theorem hit_true (ha : (0:ℤ)<b.a) (data : Base b.shape o u v x y l B (embed z) b.i b.j b.a)
    {p : Code} {s : Plane} (row : Spokes o u v s l B (embed z) p) :
    signedHit b z p=true := by
  apply (mixedZero_iff _ _ _ _ data.positive (denominator_pos ha data).ne' (base_scale data)).mpr
  have h₁ := common data.anchors data.left
  have h₂ := common data.anchors row
  have eq : B*((L b.shape b.i).atReal (embed z)-(L b.shape p).atReal (embed z)+
      B*((Q b.shape b.i).atReal (embed z)-(Q b.shape p).atReal (embed z)))=0 := by
    linear_combination h₂-h₁
  simpa [li,qi,embed_eval] using (mul_eq_zero.mp eq).resolve_left data.positive.ne'

theorem inner_true (data : Base b.shape o u v x y l B (embed z) b.i b.j b.a)
    {p q : Code} {s t : Plane} (rows : Spokes o u v s l B (embed z) p)
    (rowt : Spokes o u v t l B (embed z) q) (dist : sqDist s t=1 ∨ sqDist s t=3) :
    signedInner b z p q=true := by
  rcases dist with ea|ea
  · let exp := insideTest b.shape b.i b.j b.a p q 1
    refine List.any_eq_true.mpr ⟨exp,by simp [insideList,exp],(zero_iff _).mpr ?_⟩
    rw [embed_eval]
    exact data.inside rows rowt (by simpa using ea)
  · let exp := insideTest b.shape b.i b.j b.a p q 3
    refine List.any_eq_true.mpr ⟨exp,by simp [insideList,exp],(zero_iff _).mpr ?_⟩
    rw [embed_eval]
    exact data.inside rows rowt (by simpa using ea)

theorem cross_true (ha : (0:ℤ)<b.a) (data : Base b.shape o u v x y l B (embed z) b.i b.j b.a)
    {p q : Code} {s t : Plane} (rows : Spokes o u v s l B (embed z) p)
    (rowt : Spokes o u v t l B (embed z) q) {k : Fin 3}
    (dist : sqDist s t=l+B*(offset k).atReal (embed z)) : signedCross b z p q k=true := by
  apply (mixedZero_iff _ _ _ _ data.positive (denominator_pos ha data).ne' (base_scale data)).mpr
  have hp := pair data.anchors rows rowt
  rw [dist] at hp
  have hc := common data.anchors data.left
  simp only [wgt,Eij,qi,cst,li,dlt,ray,Bank.den,embed_neg,embed_add,embed_sub,embed_mul,
    embed_num,embed_eval]
  rw [←data.scale]
  linear_combination (sep b.shape b.i b.j).atReal (embed z)*(-hp+hc)

theorem level_iff (ha : (0:ℤ)<b.a) (data : Base b.shape o u v x y l B (embed z) b.i b.j b.a)
    (k : Fin 3) (target : Q3) :
    levelTest b z k target=true ↔ l+B*(offset k).atReal (embed z)=embed target := by
  rw [levelTest,mixedZero_iff _ _ _ _ data.positive (denominator_pos ha data).ne' (base_scale data)]
  simp only [Eij,cst,qi,wgt,li,dlt,ray,Bank.den,embed_add,embed_sub,embed_mul,embed_num,embed_eval]
  have hc := common data.anchors data.left
  let E := (sep b.shape b.i b.j).atReal (embed z)
  have dp : (0:ℝ)<b.shape.D := by exact_mod_cast det_pos b.shape
  have ep : 0<E := by simpa [E,Eij,Bank.den,embed_eval] using denominator_pos ha data
  rw [←data.scale]
  let val := l+B*(offset k).atReal (embed z)-embed target
  have form : E*((b.shape.N:ℝ)-(b.shape.D:ℝ)*embed target)+
      B^2*E*(Q b.shape b.i).atReal (embed z)+
      B*(E*((L b.shape b.i).atReal (embed z)+(b.shape.D:ℝ)*(offset k).atReal (embed z))) =
      val*((b.shape.D:ℝ)*E) := by
    dsimp [val,E]
    linear_combination -(sep b.shape b.i b.j).atReal (embed z)*hc
  rw [form]
  constructor
  · intro zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (mul_pos dp ep).ne')
  · intro valEq
    have zero : val=0 := sub_eq_zero.mpr valEq
    rw [zero,zero_mul]

#print axioms denominator_pos
#print axioms hit_true
#print axioms cross_true
#print axioms level_iff
end Erdos132.ThreeSpokePositive
