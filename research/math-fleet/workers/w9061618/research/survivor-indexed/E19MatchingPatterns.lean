import E19TrimmedH3

namespace E19MatchingPatterns
open E19ProceduralCensus E19RestrictedCensus E19TrimmedH3 E19Unordered
open E19CensusInduction E19LayerWitness E19CensusAdvance E19AutomaticExtension
open E19TransportExtension E19PrunedTail

def apart (a b : Nat) : Bool := (a &&& b) == 0

def hasThree (rows : Family) : Bool :=
  rows.any fun a => rows.any fun b => apart a b && rows.any fun c => apart a c && apart b c

theorem matching_iff {rows : Family} : hasThree rows = true ↔
    ∃ a∈rows, ∃ b∈rows, ∃ c∈rows, a &&& b=0 ∧ a &&& c=0 ∧ b &&& c=0 := by
  simp only [hasThree,List.any_eq_true,apart,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨a,ha,b,hb,ab,c,hc,ac,bc⟩
    exact ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩
  · rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩
    exact ⟨a,ha,b,hb,ab,c,hc,ac,bc⟩

private theorem eq_bits {f : Nat → Nat} {x y a b : Nat}
    (px : sameIncidence f x a) (py : sameIncidence f y b) (ab : a &&& b=0) :
    x &&& y=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  calc
    (x &&& y).testBit i = (a &&& b).testBit (f i) := by simp only [Nat.testBit_and,px i,py i]
    _ = (0 : Nat).testBit i := by simp [ab]

theorem matching_back {old model : Family} (edge : Equivalent 12 old model)
    (hit : hasThree model = true) : hasThree old = true := by
  obtain ⟨f,_,_,_,_,_,backward⟩ := edge
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := matching_iff.mp hit
  obtain ⟨x,hx,px⟩ := backward a ha
  obtain ⟨y,hy,py⟩ := backward b hb
  obtain ⟨z,hz,pz⟩ := backward c hc
  exact matching_iff.mpr ⟨x,hx,y,hy,z,hz,eq_bits px py ab,eq_bits px pz ac,eq_bits py pz bc⟩

private theorem matching_mono {xs ys : Family} (inside : ∀ m∈xs,m∈ys)
    (has : hasThree xs=true) : hasThree ys=true := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := matching_iff.mp has
  exact matching_iff.mpr ⟨a,inside a ha,b,inside b hb,c,inside c hc,ab,ac,bc⟩

def crossed (q : Nat) (rows : Family) := rows.all fun m => !(apart q m)
def crossedQuads (rows : Family) : Prop :=
  ∀ q∈rows, (points q).length=4 → ∀ r∈rows, q &&& r ≠ 0

private theorem size_eq {f g : Nat → Nat} (gf : ∀ x,g (f x)=x) (fg : ∀ y,f (g y)=y)
    (fix : ∀ x,12≤x → f x=x) {m n : Nat} (bound : m<2^12) (pair : sameIncidence f m n) :
    (points n).length=(points m).length := by
  have moved : move g m=n := by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [move_bit gf fix bound]
    simpa only [fg] using pair (g v)
  rw [←moved,move_size gf fg fix bound]

private theorem crossed_transfer {old model : Family} (edge : Equivalent 12 old model)
    (bounded : ∀ m∈old,m<2^12) (cross : crossedQuads old) : crossedQuads model := by
  obtain ⟨f,g,gf,fg,fix,_,backward⟩ := edge
  intro q hq quad r hr zero
  obtain ⟨a,ha,qa⟩ := backward q hq
  obtain ⟨b,hb,rb⟩ := backward r hr
  exact cross a ha ((size_eq gf fg fix (bounded a ha) qa).symm.trans quad) b hb (eq_bits qa rb zero)

def step (keep : Family → Bool) (gate : Family → Nat → Bool) (source : Pool) : Pool :=
  dedup (source.flatMap fun p => if keep p then
    ((candidates p).filter (gate p)).map (E19ProceduralCensus.child E19ProceduralOrder.order p)
    else [])

private theorem step_member {keep : Family → Bool} {gate : Family → Nat → Bool} {source : Pool}
    {p : Family} {x : Nat} (hp : p∈source) (hx : x∈candidates p)
    (parent : keep p=true) (allowed : gate p x=true) :
    E19ProceduralCensus.child E19ProceduralOrder.order p x ∈ step keep gate source := by
  unfold step
  apply kept
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  simp only [parent,if_true]
  exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,allowed⟩,rfl⟩

def ninePool : Pool := step (fun p => !hasThree p)
  (fun p x => onlyThree (points x).length && !hasThree (x::p)) (models onlyThree 8)

def sevenPool : Pool := step (fun _ => true)
  (fun p x => ((points x).length == 4) && crossed x p) (models onlyThree 6)

def audit : Bool := ((models onlyThree 8).all regular && ninePool.all colorful) &&
  ((models onlyThree 6).all regular && sevenPool.all colorful)

private theorem certify_step {rows p : Family} {x : Nat} {pool : Pool}
    (moved : Equivalent 12 rows (x::p))
    (mem : E19ProceduralCensus.child E19ProceduralOrder.order p x∈pool)
    (ready : pool.all colorful=true) : Certified rows := by
  obtain ⟨target,code,color,good⟩ := certified_palette (List.all_eq_true.mp ready _ mem)
  exact ⟨target,code,E19Unordered.trans moved (E19Unordered.trans (child_equivalent _ p x) color),good⟩

theorem ninth {m : Nat} {old : Family} (okay : passed onlyThree 8=true) (audited : audit=true)
    (legal : Legal (m::old)) (nd : (m::old).Nodup) (eight : old.length=8)
    (triples : E19TripleParents.Triples (m::old)) (none : hasThree (m::old)=false) : Certified (m::old) := by
  obtain ⟨regulars,_⟩ := Bool.and_eq_true_iff.mp okay
  obtain ⟨za,_⟩ := Bool.and_eq_true_iff.mp audited
  obtain ⟨checked,colors⟩ := Bool.and_eq_true_iff.mp za
  have rules : ∀ j<8,∀ p∈models onlyThree j, regular p=true := by
    intro j hj p hp
    exact List.all_eq_true.mp (List.all_eq_true.mp regulars j (List.mem_range.mpr hj)) p hp
  have lo : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
  have oldND := (List.nodup_cons.mp nd).2
  obtain ⟨p,hp,iso⟩ := E19RestrictedCensus.original rules old lo oldND eight
    (triple_eligible (fun a ha => triples a (.tail _ ha)))
  obtain ⟨x,hx,edge⟩ := visit iso oldND legal (List.all_eq_true.mp checked p hp)
  have noNew : hasThree (x::p)=false := Bool.eq_false_iff.mpr (fun pos => by
    have contradiction := matching_back edge pos
    simp [none] at contradiction)
  have noOld : hasThree p=false := Bool.eq_false_iff.mpr (fun pos => by
    have contradiction := matching_mono (fun a ha => List.mem_cons_of_mem x ha) pos
    simp [noNew] at contradiction)
  have three := transport edge legal.bounds (triple_eligible triples) x List.mem_cons_self
  apply certify_step edge (pool := ninePool) _ colors
  exact step_member hp hx (by simp [noOld]) (by simp [three,noNew])

theorem seventh {q : Nat} {old : Family} (okay : passed onlyThree 8=true) (audited : audit=true)
    (legal : Legal (q::old)) (nd : (q::old).Nodup) (six : old.length=6)
    (quad : (points q).length=4) (triples : E19TripleParents.Triples old)
    (cross : crossedQuads (q::old)) : Certified (q::old) := by
  obtain ⟨regulars,_⟩ := Bool.and_eq_true_iff.mp okay
  obtain ⟨_,zb⟩ := Bool.and_eq_true_iff.mp audited
  obtain ⟨checked,colors⟩ := Bool.and_eq_true_iff.mp zb
  have rules : ∀ j<6,∀ p∈models onlyThree j, regular p=true := by
    intro j hj p hp
    exact List.all_eq_true.mp (List.all_eq_true.mp regulars j (List.mem_range.mpr (by omega))) p hp
  have lo : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
  have oldND := (List.nodup_cons.mp nd).2
  obtain ⟨p,hp,iso⟩ := E19RestrictedCensus.original rules old lo oldND six (triple_eligible triples)
  obtain ⟨x,hx,edge⟩ := visit iso oldND legal (List.all_eq_true.mp checked p hp)
  have oldShape := transport iso lo.bounds (triple_eligible triples)
  have four : (points x).length=4 := by
    obtain ⟨f,g,gf,fg,fix,forward,_⟩ := edge
    obtain ⟨n,hn,pair⟩ := forward q List.mem_cons_self
    have hn4 := (size_eq gf fg fix (legal.bounds q List.mem_cons_self) pair).trans quad
    rcases List.mem_cons.mp hn with same | inside
    · exact same ▸ hn4
    · have hn3 : (points n).length=3 := beq_iff_eq.mp (oldShape n inside)
      omega
  have crossing := crossed_transfer edge legal.bounds cross x List.mem_cons_self four
  have guard : crossed x p=true := by
    apply List.all_eq_true.mpr
    intro n hn
    simp [apart,crossing n (List.mem_cons_of_mem x hn)]
  apply certify_step edge (pool := sevenPool) _ colors
  exact step_member hp hx rfl (by simp [four,guard])

end E19MatchingPatterns
#print axioms E19MatchingPatterns.matching_back
#print axioms E19MatchingPatterns.ninth
#print axioms E19MatchingPatterns.seventh
