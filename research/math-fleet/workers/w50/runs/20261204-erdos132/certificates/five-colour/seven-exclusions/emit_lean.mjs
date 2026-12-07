function sevenGram(data,ids){
 const lines=["import PatternRestriction","import Mathlib.Tactic.NormNum","import Mathlib.Tactic.Ring","import Mathlib.Data.Matrix.Notation","","namespace Erdos132.FiveColourSevenGram","open Erdos132.PlanarGram Erdos132.PatternSoundness Erdos132.PatternRestriction","set_option maxRecDepth 10000","set_option maxHeartbeats 0",""];
 const e=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1},V=v=>'!['+v.join(',')+']';
 const matrix=(w,n)=>V(Array.from({length:n},(_,i)=>V(Array.from({length:n},(_,j)=>i===j?0:w[e(n,i,j)]))));
 function times(items,unit){return items.length?items.join(' * '):unit}
 const pow=(x,p)=>p===1?x:x+' ^ '+p;
 function make(id,q){
  lines.push('def pat'+id+' : Colouring 7 5 := '+matrix(q.pattern,q.n),'');
  const expr=f=>f.length===1?'(x '+f[0]+')':'(x '+f[0]+' - x '+f[1]+')';
  const factors=q.product.map(([f,p])=>pow(expr(f),p)),left='('+q.scale+' : ℝ) * '+times(factors,'1');
  const det=(o,r,c)=>{
   const d=(i,j)=>i===j?'0':'x '+q.pattern[e(q.n,i,j)];
   const g=(i,j)=>'('+d(o,r[i])+' + '+d(o,c[j])+' - '+d(r[i],c[j])+')';
   return '('+g(0,0)+' * ('+g(1,1)+' * '+g(2,2)+' - '+g(1,2)+' * '+g(2,1)+') - '+g(0,1)+' * ('+g(1,0)+' * '+g(2,2)+' - '+g(1,2)+' * '+g(2,0)+') + '+g(0,2)+' * ('+g(1,0)+' * '+g(2,1)+' - '+g(1,1)+' * '+g(2,0)+'))';
  };
  const terms=[],expanded=[];
  for(const [o,r,c,p]of q.terms){
   const mult='('+p.map(([v,ex])=>'('+v+' : ℝ)'+ex.map((q,i)=>q?' * '+pow('(x '+i+')',q):'').join('')).join(' + ')+')';
   terms.push('('+mult+',⟨'+o+','+V(r)+','+V(c)+'⟩)');
   expanded.push(mult+' * '+det(o,r,c));
  }
  lines.push('theorem impossible'+id+' : ¬Realizable pat'+id+' := by','  rintro ⟨p,x,pi,xi,edge⟩',
   '  have hits : ∀c : Fin 5,∃i j : Fin 7,i<j ∧ pat'+id+' i j=c := by decide +kernel',
   '  have positive (i : Fin 5) : x i≠0 := colour_ne_zero p pi pat'+id+' x edge hits i',
   '  have diff (i j : Fin 5) (h : i≠j) : x i-x j≠0 := sub_ne_zero.mpr (xi.ne h)',
   '  apply excludes_pattern p pat'+id+' x edge ['+terms.join(',')+'] (lhs := '+left+')');
  let nz='(by norm_num : ('+q.scale+' : ℝ) ≠ 0)';for(const [f,p]of q.product){let z=f.length===1?'(positive '+f[0]+')':'(diff '+f[0]+' '+f[1]+' (by decide))';if(p!==1)z='(pow_ne_zero '+p+' '+z+')';nz='(mul_ne_zero '+nz+' '+z+')'}
  lines.push('  · exact '+nz,'  · change '+left+' = '+expanded.reduceRight((a,v)=>'('+v+' + '+a+')','0'),'    ring','','#print axioms Erdos132.FiveColourSevenGram.impossible'+id,'');
 }
 for(const id of ids)make(id,data[id]);
 lines.push('end Erdos132.FiveColourSevenGram','');return lines.join('\n');
}
import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { join } from "node:path";
const [dataPath, dest] = process.argv.slice(2);
const input = readFileSync(dataPath);
if (createHash("sha256").update(input).digest("hex") !== "e9159dd0d05deb2781cd86b666ac7f657df170cc215a4fb015c646f585b04192") throw Error("signed source hash");
const raw = JSON.parse(input);
const ids = Object.keys(raw).map(Number).sort((a,b)=>a-b);
if (ids.length !== 30) throw Error("invalid signed bank");
for (let i=0; i<6; i++) {
  const source = sevenGram(raw, ids.slice(5*i,5*i+5));
  writeFileSync(join(dest, "FiveColourSevenGram"+i+".lean"), source);
}
