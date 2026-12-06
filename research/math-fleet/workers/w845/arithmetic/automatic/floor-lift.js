'use strict';
// All finite tables are checked by an exact polynomial identity before use.
const PERIOD=20160;
let tables;
function ordinary(){
 if(tables)return tables;
 const g=new Uint8Array(PERIOD);g[0]=1;
 let denom=[1], numerator=[1];
 for(let k=1;k<=9;k++){
   for(let n=k;n<PERIOD;n++)g[n]=(g[n]+g[n-k])&3;
   const old=denom;denom=[...old,...Array(k).fill(0)];
   old.forEach((v,i)=>denom[i+k]-=v);
   if(k>1){const r=numerator;numerator=[...r,...Array(k).fill(0)];
     r.forEach((v,i)=>numerator[i+k]^=v);}
 }
 for(let n=0;n<PERIOD+denom.length-1;n++){
   let sum=0;for(let i=0;i<denom.length;i++)if(n>=i&&n-i<PERIOD)sum+=g[n-i]*denom[i];
   if((sum&3)!==((n===0?1:n===PERIOD?-1:0)&3))throw Error('ordinary period certificate');
 }
 const taps=numerator.flatMap((c,i)=>c?[i]:[]);
 if(g.slice(-44).some(v=>v!==0))throw Error('negative-wrap calibration');
 const baseline=Array.from(g,(_,n)=>taps.reduce((z,d)=>z^(g[(n-d+PERIOD)%PERIOD]>>1),0));
 const p=Array.from(g,v=>v&1);
 const half=PERIOD/2;
 if(!p.every((v,i)=>v===p[i%half])||!baseline.every((v,i)=>v===baseline[i%half]))
   throw Error('short period failure');
 tables={period:half,taps,baseline:baseline.slice(0,half),parity:p.slice(0,half)};
 return tables;
}
function safeDegree(n){if(!Number.isSafeInteger(n)||n<0)throw Error('invalid degree');}
function unsignedParity(n) {safeDegree(n);const t=ordinary();return t.parity[n%t.period];}
// targetSign(n) is a freely chosen sign, used only where partition parity is odd.
// row(k,j) is the given signed input of weight 2 <= k <= 9.
function firstSign(n,row,targetSign) {
 safeDegree(n);const {taps,baseline,parity,period}=ordinary();
 let f=baseline[n%period];
 for(const d of taps)if(n>=d&&parity[(n-d)%period]){
   const a=targetSign(n-d);if(a!==1&&a!==-1)throw Error('bad target sign');f^=+(a===-1);
 }
 for(let k=2;k<=9;k++){
   const a=row(k,Math.floor(n/k));if(a!==1&&a!==-1)throw Error('bad row sign');f^=+(a===-1);
 }
 return 1-2*f;
}
// A direct least-significant-digit construction of u(floor(n/k)).
// The kernel state q is a tuple indexed by residues. Terminal signs include
// any original signed transition weights by absorbing them into the two signed
// copies of each state.
function floorMachine(row,k,base,limit=100000){
 if(!Number.isSafeInteger(k)||k<1||!Number.isSafeInteger(base)||base<2)throw Error('bad parameters');
 const ids=new Map(),states=[],output=[],next=[];
 function add(v){const key=v.join(',');if(!ids.has(key)){
   if(states.length>=limit)throw Error('incomplete: floor-machine budget');
   ids.set(key,states.length);states.push(v);
 }return ids.get(key);}
 function update(q,d){
   const state=q>>1, neg=q&1, [r,w]=row.digits[state][d];
   return 2*r+(neg^+(w<0));
 }
 add(Array(k).fill(2*row.start));
 for(let i=0;i<states.length;i++){
   const v=states[i];output.push(row.terminal[v[0]>>1]*(v[0]&1?-1:1));
   next.push(Array.from({length:base},(_,d)=>add(v.map((_,r)=>{
     const j=base*r+d;return update(v[j%k],Math.floor(j/k));
   }))));
 }
 return {base,start:0,value:output,next};
}
module.exports={ordinary,unsignedParity,firstSign,floorMachine};