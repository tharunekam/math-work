import ZeroTransfer
namespace PentominoZeroEdge
open PentominoStateSet

structure Group where
  d : Nat
  near : Nat
  far : List Nat
  deriving DecidableEq

def groupCheck (G : Group) :=
  let small := frontier G.d G.near 43
  let stable := frontier G.d G.near 73
  included (frontier G.d G.near 79) stable && G.far.all (fun b=>
    let endStates := frontier G.d b 15
    separated G.d small endStates && separated G.d stable endStates)

theorem member_record {G : Group} {b : Nat} (ok : groupCheck G=true) (belongs : b∈G.far) :
    record G.d G.near b=true := by
  obtain ⟨cycle,results⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,large⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp results b belongs)
  simp only [record,cycle,small,large,Bool.and_self]

def groups : Array Group := #[
  ⟨5,4,[551]⟩,
  ⟨5,8,[175]⟩,
  ⟨5,15,[198,211,557]⟩,
  ⟨5,16,[551]⟩,
  ⟨5,62,[213,217,236,575]⟩,
  ⟨5,63,[237]⟩,
  ⟨5,66,[213,217,236,575]⟩,
  ⟨5,156,[202,212,225]⟩,
  ⟨5,162,[207]⟩,
  ⟨5,164,[213,217,236,575]⟩,
  ⟨5,175,[320,324,330]⟩,
  ⟨5,177,[202,212,225]⟩,
  ⟨5,178,[213,217,236,575]⟩,
  ⟨5,179,[237]⟩,
  ⟨5,182,[573]⟩,
  ⟨5,184,[237]⟩,
  ⟨5,187,[269]⟩,
  ⟨5,188,[573]⟩,
  ⟨5,189,[269]⟩,
  ⟨5,194,[269]⟩,
  ⟨5,198,[255,300,306]⟩,
  ⟨5,202,[205]⟩,
  ⟨5,205,[212,225]⟩,
  ⟨5,206,[573]⟩,
  ⟨5,211,[255,300,306]⟩,
  ⟨5,227,[319,323]⟩,
  ⟨5,255,[557]⟩,
  ⟨5,269,[534]⟩,
  ⟨5,300,[557]⟩,
  ⟨5,306,[557]⟩,
  ⟨5,308,[551]⟩,
  ⟨5,318,[543]⟩,
  ⟨5,333,[543]⟩,
  ⟨7,11,[529]⟩,
  ⟨7,276,[529]⟩,
  ⟨7,309,[550]⟩,
  ⟨7,578,[41,211]⟩,
  ⟨9,8,[540]⟩,
  ⟨9,11,[528]⟩,
  ⟨9,15,[561]⟩,
  ⟨9,18,[547]⟩,
  ⟨9,223,[301,307]⟩,
  ⟨9,258,[550]⟩,
  ⟨9,268,[535]⟩,
  ⟨9,278,[530]⟩,
  ⟨9,281,[528,529]⟩,
  ⟨9,299,[560]⟩,
  ⟨9,300,[561]⟩,
  ⟨9,301,[558,562]⟩,
  ⟨9,307,[558]⟩,
  ⟨9,310,[551]⟩,
  ⟨9,311,[522,552]⟩,
  ⟨9,312,[548]⟩,
  ⟨9,314,[550]⟩,
  ⟨9,321,[547]⟩,
  ⟨9,322,[543]⟩,
  ⟨9,324,[540]⟩,
  ⟨9,330,[540]⟩,
  ⟨9,576,[528,529,540,550]⟩,
  ⟨9,577,[439,492,493]⟩,
  ⟨9,578,[30,198,371,390,398]⟩,
  ⟨9,579,[10,186,268,275,278,299,311,322]⟩,
  ⟨11,19,[543]⟩,
  ⟨11,223,[297]⟩,
  ⟨11,252,[563]⟩,
  ⟨11,259,[551]⟩,
  ⟨11,269,[519,536]⟩,
  ⟨11,276,[528]⟩,
  ⟨11,279,[531]⟩,
  ⟨11,292,[526]⟩,
  ⟨11,297,[558,562]⟩,
  ⟨11,302,[563]⟩,
  ⟨11,312,[554]⟩,
  ⟨11,315,[551]⟩,
  ⟨11,320,[540]⟩,
  ⟨11,325,[541,545]⟩,
  ⟨11,328,[543]⟩,
  ⟨11,576,[543,551]⟩,
  ⟨11,577,[123,124,480]⟩,
  ⟨11,578,[372,381,391,403,405,417]⟩,
  ⟨11,579,[19,252,257,267,269,277,279,302,312,325]⟩,
  ⟨13,255,[561]⟩,
  ⟨13,306,[561]⟩,
  ⟨13,307,[562]⟩,
  ⟨13,327,[547]⟩,
  ⟨13,576,[522,552,563]⟩,
  ⟨13,577,[467,479,487,495]⟩,
  ⟨13,578,[45,360,380,404,412,415,416]⟩,
  ⟨13,579,[280,313,323,328]⟩,
  ⟨15,577,[120,460,461,469,488,490,491,494,498,499]⟩,
  ⟨15,578,[377,394,409,410,418,419,422]⟩,
  ⟨15,579,[283]⟩]

def group (j : Nat) := (groups[j]?).getD ⟨0,0,[]⟩

def blocks (a b : Nat) := (List.range 92).any fun j=>
  let g := group j
  (g.near==a && g.far.contains b) || (g.near==b && g.far.contains a)

theorem table_bounds : ∀ i : Fin 92, (group i.val).d≤15 := by decide +kernel

theorem from_block {a b : Nat} (proofs : ∀ i : Fin 92,groupCheck (group i.val)=true)
    (hit : blocks a b=true) : ∃ d≤15,record d a b=true ∨ record d b a=true := by
  obtain ⟨j,bound,why⟩ := List.any_eq_true.mp hit
  let i : Fin 92 := ⟨j,List.mem_range.mp bound⟩
  refine ⟨(group j).d,table_bounds i,?_⟩
  rcases Bool.or_eq_true.mp why with f|r
  · obtain ⟨e,m⟩ := Bool.and_eq_true_iff.mp f
    have eq : (group j).near=a := by simpa using e
    exact Or.inl (eq ▸ member_record (proofs i) (by simpa using m))
  · obtain ⟨e,m⟩ := Bool.and_eq_true_iff.mp r
    have eq : (group j).near=b := by simpa using e
    exact Or.inr (eq ▸ member_record (proofs i) (by simpa using m))

end PentominoZeroEdge
#print axioms PentominoZeroEdge.from_block
