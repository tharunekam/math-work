export function exportTwoSquares(boards, sizes, checkBoard){

 if(boards.length!==2||sizes.length!==2||sizes.some(s=>!Number.isInteger(s)||s<=0||s%2))throw Error("two even positive sides required");
 const results=boards.map((rows,i)=>checkBoard(rows,sizes[i],sizes[i]));
 const labels=results.flatMap(r=>r.labels), N=48;
 const wanted=Array.from({length:N},(_,i)=>i+1);
 if(JSON.stringify(labels.slice().sort((a,b)=>a-b))!==JSON.stringify(wanted))throw Error("wrong certified inventory");
 for(let i=0;i<2;i++)if(results[i].unused!==0)throw Error("area mismatch");
 const tileRows=boards.flatMap((rows,i)=>rows.map(([k,x,y,w])=>[k,i,x,y,w===k])).sort((a,b)=>a[0]-b[0]);
 const check="proof of the registered two-square witness";
 let s="import OMAReductions.R_mo_314229_R1\n\n/-! Integral "+check+". -/\n";
 s+="namespace W101.TwoBoardWitness\nopen OMA.S_mo_314229\n\n";
 s+="private structure Piece where\n  group : Fin 2\n  x : ℕ\n  y : ℕ\n  upright : Bool\n\n";
 s+="private def piece : ℕ → Piece\n"+tileRows.map(([k,i,x,y,r])=>"  | "+k+" => ⟨"+i+", "+x+", "+y+", "+r+"⟩").join("\n")+"\n  | _ => ⟨0, 0, 0, true⟩\n\n";
 s+="private def half (i : Fin 2) : ℕ :=\n  if i = 0 then "+(sizes[0]/2-1)+" else "+(sizes[1]/2-1)+"\n\n";
 s+="def side (i : Fin 2) : ℕ := 2 * (half i + 1)\n\n";
 s+="private def keys : List ℕ := ["+wanted.join(", ")+"]\n\n";
 s+="private def bounded (k : ℕ) : Bool :=\n  decide ((piece k).x + wd k (piece k).upright ≤ side (piece k).group ∧\n    (piece k).y + ht k (piece k).upright ≤ side (piece k).group)\n\n";
 s+="private def separate (k l : ℕ) : Bool :=\n  decide (k = l ∨ (piece k).group ≠ (piece l).group ∨\n    (piece k).x + wd k (piece k).upright ≤ (piece l).x ∨\n    (piece l).x + wd l (piece l).upright ≤ (piece k).x ∨\n    (piece k).y + ht k (piece k).upright ≤ (piece l).y ∨\n    (piece l).y + ht l (piece l).upright ≤ (piece k).y)\n\n";
 const domain="(Finset.Icc 1 48)";
 s+="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 32000000 in\n";
   s+="theorem _root_.OMA.solution : OMA.R_mo_314229_R1.H2 := by\n  refine ⟨48, 0, fun k => (piece k).group, half, fun k => (piece k).x,\n    fun k => (piece k).y, fun k => (piece k).upright, ?_, ?_, ?_⟩\n";
 s+="  · intro i\n    fin_cases i <;> decide +kernel\n";
 s+="  · intro k hk\n    have eq : keys.toFinset = "+domain+" := by decide +kernel\n    have mem : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)\n    have hv : keys.all bounded = true := by decide +kernel\n    exact of_decide_eq_true (List.all_eq_true.mp hv k mem)\n";
 s+="  · intro k hk l hl ne same\n    have eq : keys.toFinset = "+domain+" := by decide +kernel\n    have mk : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)\n    have ml : l ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hl)\n    have hv : keys.all (fun a => keys.all (separate a)) = true := by decide +kernel\n    have h := List.all_eq_true.mp (List.all_eq_true.mp hv k mk) l ml\n    unfold separate at h\n    exact ((of_decide_eq_true h).resolve_left ne).resolve_left (fun e => e same)\n\n";
 s+="#print axioms "+"OMA.solution"+"\n\nend W101.TwoBoardWitness\n";
 return s;
}
