export function exportTwoSquares(boards, sizes, checkBoard){
 if(boards.length!==2)throw Error("two boards required");
 return exportPrefixPacking(boards,sizes,48,checkBoard,true);
}

export function exportPrefixPacking(boards,sizes,N,checkBoard,includeAxiomReport=false){
 const groups=boards.length;
 if(!Number.isInteger(N)||N<1)throw Error("expected a positive prefix length");

 if(groups<2||sizes.length!==groups||sizes.some(s=>!Number.isInteger(s)||s<=0||s%2))throw Error("expected positive even board sides");
 const results=boards.map((rows,i)=>checkBoard(rows,sizes[i],sizes[i]));
 const labels=results.flatMap(r=>r.labels);
 const wanted=Array.from({length:N},(_,i)=>i+1);
 if(JSON.stringify(labels.slice().sort((a,b)=>a-b))!==JSON.stringify(wanted))throw Error("wrong certified inventory");
 for(let i=0;i<groups;i++)if(results[i].unused!==0)throw Error("area mismatch");
 const tileRows=boards.flatMap((rows,i)=>rows.map(([k,x,y,w])=>[k,i,x,y,w===k])).sort((a,b)=>a[0]-b[0]);
 const check=groups===2?"proof of the registered two-square witness":"proof of the registered multi-square witness";
 const ns=groups===2?"W101.TwoBoardWitness":"W101.SquarePacking";
 let s="import OMAReductions.R_mo_314229_R1\n\n/-! Integral "+check+". -/\n";
 s+="namespace "+ns+"\nopen OMA.S_mo_314229\n\n";
 s+="private structure Piece where\n  group : Fin "+groups+"\n  x : ℕ\n  y : ℕ\n  upright : Bool\n\n";
 s+="private def piece : ℕ → Piece\n"+tileRows.map(([k,i,x,y,r])=>"  | "+k+" => ⟨"+i+", "+x+", "+y+", "+r+"⟩").join("\n")+"\n  | _ => ⟨0, 0, 0, true⟩\n\n";
 const halves=sizes.map((side,i)=>i===groups-1?String(side/2-1):"if i = "+i+" then "+(side/2-1)+" else ").join("");
 s+="private def half (i : Fin "+groups+") : ℕ :=\n  "+halves+"\n\n";
 s+="def side (i : Fin "+groups+") : ℕ := 2 * (half i + 1)\n\n";
 s+="private def keys : List ℕ := ["+wanted.join(", ")+"]\n\n";
 s+="private def bounded (k : ℕ) : Bool :=\n  decide ((piece k).x + wd k (piece k).upright ≤ side (piece k).group ∧\n    (piece k).y + ht k (piece k).upright ≤ side (piece k).group)\n\n";
 s+="private def separate (k l : ℕ) : Bool :=\n  decide (k = l ∨ (piece k).group ≠ (piece l).group ∨\n    (piece k).x + wd k (piece k).upright ≤ (piece l).x ∨\n    (piece l).x + wd l (piece l).upright ≤ (piece k).x ∨\n    (piece k).y + ht k (piece k).upright ≤ (piece l).y ∨\n    (piece l).y + ht l (piece l).upright ≤ (piece k).y)\n\n";
 const domain="(Finset.Icc 1 "+N+")";
 s+="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 32000000 in\n";
   s+="theorem _root_.OMA.solution : OMA.R_mo_314229_R1.H2 := by\n  refine ⟨"+N+", "+(groups-2)+", fun k => (piece k).group, half, fun k => (piece k).x,\n    fun k => (piece k).y, fun k => (piece k).upright, ?_, ?_, ?_⟩\n";
 s+="  · intro i\n    fin_cases i <;> decide +kernel\n";
 s+="  · intro k hk\n    have eq : keys.toFinset = "+domain+" := by decide +kernel\n    have mem : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)\n    have hv : keys.all bounded = true := by decide +kernel\n    exact of_decide_eq_true (List.all_eq_true.mp hv k mem)\n";
 s+="  · intro k hk l hl ne same\n    have eq : keys.toFinset = "+domain+" := by decide +kernel\n    have mk : k ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hk)\n    have ml : l ∈ keys := List.mem_toFinset.mp (eq.symm ▸ hl)\n    have hv : keys.all (fun a => keys.all (separate a)) = true := by decide +kernel\n    have h := List.all_eq_true.mp (List.all_eq_true.mp hv k mk) l ml\n    unfold separate at h\n    exact ((of_decide_eq_true h).resolve_left ne).resolve_left (fun e => e same)\n\n";
 if(includeAxiomReport)s+="#print axioms OMA.solution\n\n";
 s+="end "+ns+"\n";
 return s;
}
