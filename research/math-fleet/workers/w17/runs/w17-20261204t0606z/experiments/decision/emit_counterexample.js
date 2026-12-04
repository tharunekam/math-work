#!/usr/bin/env node
"use strict";
// Emit an exact real-arithmetic counterexample query. No solver answer is assumed.
// node emit_counterexample.js [--residual] > vega.smt2
const nb=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
const vs=Array.from({length:16},(_,i)=>i),full=65535;
function graphSets() {
 const ind=new Uint8Array(65536);ind[0]=1;
 for(let mask=1;mask<=full;mask++){const b=mask&-mask,i=31-Math.clz32(b),r=mask^b;ind[mask]=ind[r]&&!(nb[i]&r)?1:0;}
 const maximal=[];const cycles=[];
 for(let m=0;m<=full;m++){
   if(ind[m]&&vs.every(i=>(m&(1<<i))||!ind[m|(1<<i)]))maximal.push(m);
   const ix=vs.filter(i=>m&(1<<i));
   if(ix.length!==5||!ix.every(i=>ix.filter(j=>nb[i]&(1<<j)).length===2))continue;
   const twin=vs.reduce((t,i)=>t|(ix.filter(j=>nb[i]&(1<<j)).length===2?1<<i:0),0);
   cycles.push({literal:m,bad:full^twin,extra:twin&~m});
 }return{ind,maximal,cycles};
}
function* emit(residual=false) {
 const {maximal,cycles}=graphSets();
 yield "; Exact H1 counterexample search on the fixed sixteen-vertex Vega graph.";
 yield "; SAT requires independent witness checking. UNSAT is not a Lean proof.";
 yield "(set-logic QF_NRA)";
 for(const i of vs)yield "(declare-const w"+i+" Real)";
 for(const i of vs)yield "(assert (>= w"+i+" 0))";
 yield "(define-fun m0 () Real 0)";yield "(define-fun E0 () Real 0)";
 for(let m=1;m<=full;m++){
   const b=m&-m,i=31-Math.clz32(b),r=m^b;
   yield "(define-fun m"+m+" () Real (+ w"+i+" m"+r+"))";
   yield "(define-fun E"+m+" () Real (+ E"+r+" (* 2 w"+i+" m"+(nb[i]&r)+")))";
 }
 yield "(assert (= m65535 1))";
 for(const [i,j]of [[8,9],[11,12],[9,14],[12,15]])yield "(assert (> (+ w"+i+" w"+j+") 0))";
 yield "(assert (<= m"+((1<<8)|(1<<10)|(1<<12)|(1<<15))+" m"+((1<<9)|(1<<11)|(1<<13)|(1<<14))+"))";
 yield "(assert (> (* 25 E65535) 4))";yield "(assert (<= (* 2 m255) 1))";
 for(const I of maximal)yield "(assert (< (* 5 m"+I+") 2))";
 if(residual){
  yield "(assert (or "+nb.map(m=>"(> (* 40000 m"+m+") 13601)").join(" ")+"))";
  for(const v of vs)yield "(assert (< (* 80 w"+v+") 17))";
  for(const c of cycles)yield "(assert (> (* 5 (+ (* 13 m"+c.bad+") (* 6 m"+c.extra+"))) 2))";
 }
 for(let I=0;I<=full;I++){
   if(I===full)continue;
   yield "(define-fun r"+I+" () Real (- 1 (* 2 m"+I+")))";
   for(const j of vs)if(!(I&(1<<j))){
     const J=full^(I|(1<<j)),q="(+ E"+I+" (* r"+I+" m"+(I&nb[j])+"))";
     const qc="(+ E"+J+" (* (- (* 2 w"+j+") r"+I+") m"+(J&nb[j])+"))";
     yield "(assert (=> (and (<= 0 r"+I+") (<= r"+I+" (* 2 w"+j+"))) (and (> (* 25 "+q+") 1) (> (* 25 (+ "+q+" "+qc+")) 2))))";
   }
 }
 yield "(check-sat)";
}
function replay(nums){
 const w=nums.map(BigInt),D=w.reduce((s,t)=>s+t,0n),mass=Array(65536).fill(0n),E=Array(65536).fill(0n);
 for(let m=1;m<=full;m++){const b=m&-m,i=31-Math.clz32(b),r=m^b;mass[m]=mass[r]+w[i];E[m]=E[r]+2n*w[i]*mass[r&nb[i]];}
 let best=null,bestP=null,count=0,configs=0;
 for(let I=0;I<=full;I++)for(const j of vs)if(!(I&(1<<j))){
  configs++;const r=D-2n*mass[I];if(r<0n||r>2n*w[j])continue;count++;
  const J=full^(I|(1<<j)),q=E[I]+r*mass[I&nb[j]],qc=E[J]+(2n*w[j]-r)*mass[J&nb[j]];
  if(best===null||q<best)best=q;if(bestP===null||q+qc<bestP)bestP=q+qc;
 }
 return{mask_pivot_configurations:configs,feasible:count,denominator:String(D*D),min_half_numerator:String(best),min_pair_numerator:String(bestP)};
}
if(typeof module!=="undefined")module.exports={emit,replay,graphSets};
if(typeof require!=="undefined"&&require.main===module){
 const option=process.argv[2];if(option&&option!=="--residual")throw Error("expected --residual or no argument");
 const once=require("node:events").once;
 (async()=>{for(const line of emit(option==="--residual"))if(!process.stdout.write(line+"\n"))await once(process.stdout,"drain");})().catch(e=>{console.error(e);process.exitCode=1;});
}
