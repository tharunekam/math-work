"use strict";
const run=function controls(proj,mix,quick=false){
let projected=0,mixed=0,completions=0,admission=0;
for(let n=2;n<=(quick?6:8);n++)for(let t=0;t<5;t++){
 const ids=Array.from({length:n-1},(_,i)=>i+1),F=t%2&&ids.length>1?[[1,2]]:[],E=7+t*2,R=ids.filter(d=>!F.some(z=>z[0]===d)),K=ids.filter(k=>!F.some(z=>z[1]===k));
 const bs=[0,1,2].map(b=>({base:2*t-15*b,cost:Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>((i*11+j*37+b*13-t*i*j+200)%57)-26))})),w=[1,2,3],mu=5;const val=BigInt(mix.bound(n,F,bs,w,mu,E).minimum);
 let best=null,actual=null;function rec(i,k,a){if(i===R.length){completions++;let e=0;for(const[d,j]of a)e+=(d-j)**2;let x=0;for(let h=0;h<3;h++)x+=w[h]*(bs[h].base+a.reduce((v,[d,j])=>v+bs[h].cost[d][j],0));const v=BigInt(x+mu*(e-E));if(best===null||v<best)best=v;if(e<=E&&(actual===null||BigInt(x)<actual))actual=BigInt(x);return;}for(let h=0;h<k.length;h++)rec(i+1,k.filter((_,j)=>j!==h),[...a,[R[i],k[h]]]);}rec(0,K,F);if(val!==best||actual!==null&&val>actual)throw Error('mix exhaustive');mixed++;
}
const mk=(s)=>({base:100*s-700,cost:Array.from({length:31},(_,d)=>Array.from({length:31},(_,k)=>(s*d*k+13*k**2+7*d**2)%167-84))});
for(let a=1;a<=8;a++){const q=proj.project(mk(a)),F=Array.from({length:24},(_,i)=>[i+1,i+1]),{mask,K}=proj.state(F),v=proj.score(q,F,mask,K);const common=65536*(q.base+F.reduce((s,[d,k])=>s+q.cost[d][k],0));let best=null,original=null;
function rec(r,k,sum,orig){if(r===31){if(best===null||sum<best)best=sum;if(original===null||orig<original)original=orig;admission++;return;}for(let i=0;i<k.length;i++){const j=k[i];rec(r+1,k.filter((_,z)=>z!==i),sum+q.c[r]+q.s[r]*q.y[j],orig+65536*q.cost[r][j]);}}rec(25,K,common,common);
if(v!==best||v>original)throw Error('projection exhaustive');projected++;}
return {mixedCases:mixed,mixedDirectAssignments:completions,projectionCases:projected,projectedDirectAssignments:admission};};
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(require("./projection"),require("./mixture"))));
