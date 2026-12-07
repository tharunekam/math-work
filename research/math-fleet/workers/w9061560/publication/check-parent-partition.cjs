"use strict";
function partition(accepted){
 const fixed="∀ c : Nat → Bool,\n    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →\n    ";
 const end=" →\n    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧\n      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b";
 const need=(ok,msg)=>{if(!ok)throw Error(msg);};
 need(accepted.target==="OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4"&&accepted.verdict==="accepted"&&accepted.hypotheses.length===4,"Unexpected closed stock verdict");
 const routes=accepted.hypotheses.map(h=>{
   need(h.startsWith(fixed)&&h.endsWith(end),"Fixed colors or progression changed");
   const middle=h.slice(fixed.length,-end.length);need(middle[0]==="("&&middle.at(-1)===")","Parentheses");
   return middle.slice(1,-1).split(/\s+∨\s+/).map(d=>{
     need(d[0]==="("&&d.at(-1)===")","Clause boundary");
     return d.slice(1,-1).split(" ∧ ").map((t,j)=>{const m=/^c (\d+) = (true|false)$/.exec(t);need(m&&Number(m[1])===56+2*j&&j<14,"Not a consecutive even-site prefix");return m[2]==="true";});
   });
 });
 const counts=[0,0,0,0],first=counts.map(()=>new Set());
 for(let mask=0;mask<16384;mask++){
   const matching=routes.flatMap((list,i)=>list.filter(d=>d.every((b,j)=>Boolean(mask&(1<<j))===b)).map(()=>i));
   need(matching.length===1,"Overlapping or missing mask "+mask);const i=matching[0],r=mask===0?null:56+2*(31-Math.clz32(mask&(-mask)));counts[i]++;first[i].add(r);
 }
 const per=first.map(s=>[...s].sort((a,b)=>(a??100)-(b??100)));const symbolic=per.map(s=>s.reduce((n,r)=>n+(r===null?1:2**(13-(r-56)/2)),0));
 need(JSON.stringify(counts)===JSON.stringify(symbolic),"First-red cardinalities disagree");return{masks:16384,per_child:counts,first_red_by_child:per,null_means:"all fourteen even sites are blue"};
}
if(require.main===module){const v=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"));const data=partition(v),bad=JSON.parse(JSON.stringify(v));bad.hypotheses[0]=bad.hypotheses[0].replace("((c 56 = true)","((c 56 = false)");let fails=false;try{partition(bad)}catch(e){fails=/Overlapping or missing mask/.test(String(e));}if(!fails)throw Error("Negative control");console.log(JSON.stringify({...data,overlap_negative_control:"passed"},null,2));}
module.exports=partition;
