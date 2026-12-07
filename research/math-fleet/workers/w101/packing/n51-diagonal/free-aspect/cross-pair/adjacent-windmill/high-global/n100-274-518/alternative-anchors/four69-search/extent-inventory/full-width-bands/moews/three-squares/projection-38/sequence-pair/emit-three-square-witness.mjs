export function exportThreeSquares(boards, sizes, checkBoard, missing=null){
 if(boards.length!==3||sizes.length!==3||sizes.some(s=>!Number.isInteger(s)||s<=0||s%2))throw Error("three even positive sides required");
 const results=boards.map((rows,i)=>checkBoard(rows,sizes[i],sizes[i]));
 const labels=results.flatMap(r=>r.labels), N=100;
 const wanted=Array.from({length:N},(_,i)=>i+1).filter(i=>i!==missing);
 if(JSON.stringify(labels.slice().sort((a,b)=>a-b))!==JSON.stringify(wanted))throw Error("wrong certified inventory");
 for(let i=0;i<3;i++)if(results[i].unused!==(i===2&&missing!==null?missing*(missing+1):0))throw Error("area mismatch");
 const tileRows=boards.flatMap((rows,i)=>rows.map(([k,x,y,w])=>[k,i,x,y,w===k])).sort((a,b)=>a[0]-b[0]);
 const check=missing===null?"proof of the registered three-square witness":"partial three-square coordinate certificate";
 let s="import OMAReductions.R_mo_314229_R1\n\n/-! Integral "+check+". -/\n";
 s+="namespace W101.ThreeBoardWitness\nopen OMA.S_mo_314229\n\n";
 s+="private structure Piece where\n  group : Fin 3\n  x : ℕ\n  y : ℕ\n  upright : Bool\n\n";
 s+="private def piece : ℕ → Piece\n"+tileRows.map(([k,i,x,y,r])=>"  | "+k+" => ⟨"+i+", "+x+", "+y+", "+r+"⟩").join("\n")+"\n  | _ => ⟨0, 0, 0, true⟩\n\n";
 s+="private def half (i : Fin 3) : ℕ :=\n  if i = 0 then "+(sizes[0]/2-1)+" else if i = 1 then "+(sizes[1]/2-1)+" else "+(sizes[2]/2-1)+"\n\n";
 s+="def side (i : Fin 3) : ℕ := 2 * (half i + 1)\n\n";
 s+="private def keys : List ℕ := ["+wanted.join(", ")+"]\n\n";
 s+="private def bounded (k : ℕ) : Bool :=\n  decide ((piece k).x + wd k (piece k).upright ≤ side (piece k).group ∧\n    (piece k).y + ht k (piece k).upright ≤ side (piece k).group)\n\n";
 s+="private def separate (k l : ℕ) : Bool :=\n  decide (k = l ∨ (piece k).group ≠ (piece l).group ∨\n    (piece k).x + wd k (piece k).upright ≤ (piece l).x ∨\n    (piece l).x + wd l (piece l).upright ≤ (piece k).x ∨\n    (piece k).y + ht k (piece k).upright ≤ (piece l).y ∨\n    (piece l).y + ht l (piece l).upright ≤ (piece k).y)\n\n";
 const domain=missing===null?"(Finset.Icc 1 100)":"((Finset.Icc 1 100).erase "+missing+")";
 if(missing!==null){
   s+="def PartialSquarePacking (absent : ℕ) : Prop :=\n  ∃ (f : ℕ → Fin 3) (x y : ℕ → ℕ) (r : ℕ → Bool),\n    let keys := (Finset.Icc 1 100).erase absent\n    (∀ i, (∑ k ∈ keys.filter (fun k => f k = i), k*(k+1))\n      + (if i = 2 then absent*(absent+1) else 0) = side i * side i) ∧\n    (∀ k ∈ keys, x k + wd k (r k) ≤ side (f k) ∧ y k + ht k (r k) ≤ side (f k)) ∧\n    (∀ k ∈ keys, ∀ l ∈ keys, k ≠ l → f k = f l →\n      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨\n      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)\n\n";
 }
 s+="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 32000000 in\n";
 if(missing===null){
   s+="theorem _root_.OMA.solution : OMA.R_mo_314229_R1.H2 := by\n  refine ⟨100, 1, fun k => (piece k).group, half, fun k => (piece k).x,\n    fun k => (piece k).y, fun k => (piece k).upright, ?_, ?_, ?_⟩\n";
 }else{
   s+="theorem all_except_"+missing+" : PartialSquarePacking "+missing+" := by\n  refine ⟨fun k => (piece k).group, fun k => (piece k).x,\n    fun k => (piece k).y, fun k => (piece k).upright, ?_, ?_, ?_⟩\n";
 }
 s+="  · intro i\n    fin_cases i <;> decide +kernel\n";
 s+="  · intro k hk\n    have eq : keys.toFinset = "+domain+" := by decide +kernel\n    have mem : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)\n    have hv : keys.all bounded = true := by decide +kernel\n    exact of_decide_eq_true (List.all_eq_true.mp hv k mem)\n";
 s+="  · intro k hk l hl ne same\n    have eq : keys.toFinset = "+domain+" := by decide +kernel\n    have mk : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)\n    have ml : l ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hl)\n    have hv : keys.all (fun a => keys.all (separate a)) = true := by decide +kernel\n    have h := List.all_eq_true.mp (List.all_eq_true.mp hv k mk) l ml\n    unfold separate at h\n    exact ((of_decide_eq_true h).resolve_left ne).resolve_left (fun e => e same)\n\n";
 s+="#print axioms "+(missing===null?"OMA.solution":"all_except_"+missing)+"\n\nend W101.ThreeBoardWitness\n";
 return s;
}
