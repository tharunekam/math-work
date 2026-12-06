"use strict";
const {innerMinor}=require('./inner-minor');
const {distanceMinor}=require('./distance-minor');
function subset(n,weights,absentRows=[],absentCols=[]) {
 const retained=absent=>Array.from({length:n},(_,i)=>i).filter(i=>!absent.includes(i));
 const rows=retained(absentRows),columns=retained(absentCols);
 const z=rows.length,ways=Array(2**z).fill(0n),count=new Uint8Array(ways.length);
 ways[0]=1n;
 for(let m=1;m<ways.length;m++){
  count[m]=1+count[m&(m-1)];
  const i=rows[count[m]-1];
  for(let bits=m;bits;bits&=bits-1){
   const bit=bits&-bits,d=Math.abs(i-columns[31-Math.clz32(bit)]);
   const w=d>0&&d<=weights.length?weights[d-1]:d;
   ways[m]+=BigInt(w)*ways[m^bit];
  }
 }
 return ways.at(-1);
}
function check() {
 let exhaustive=0,random=0,whole=0;
 function compare(n,w,r=[],c=[]) {
  const x=innerMinor(n,w,r,c),y=subset(n,w,r,c);
  if(x!==y)throw Error(JSON.stringify({n,w,r,c,x:String(x),y:String(y)}));
 }
 for(let n=0;n<=6;n++){
  const sets=Array.from({length:2**n},(_,m)=>Array.from({length:n},(_,i)=>i).filter(i=>m>>i&1));
  const cases=[[],[0],[2,1],[3,0,7]].filter(a=>a.length<=Math.max(0,n-1));
  for(const w of cases)for(const r of sets)for(const c of sets)if(r.length===c.length){
   compare(n,w,r,c);exhaustive++;
  }
 }
 let seed=85307;
 function index(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
 function choose(n,k){const a=Array.from({length:n},(_,i)=>i);for(let j=0;j<k;j++){const s=j+index(n-j);[a[j],a[s]]=[a[s],a[j]];}return a.slice(0,k);}
 for(let n=7;n<=13;n++)for(let j=0;j<25;j++){
  const k=index(n+1),R=index(Math.min(6,n));
  const w=Array.from({length:R},()=>index(9));
  compare(n,w,choose(n,k),choose(n,k));random++;
 }
 for(let n=4;n<=17;n++){
  for(const w of [[2,1],[3,1,2]]){compare(n,w);whole++;}
 }
 for(let n=18;n<=22;n++)if(innerMinor(n,[1,2])!==distanceMinor(n))throw Error('natural reference mismatch '+n);
 return {exhaustive,random,whole,largestWholeDirect:17,naturalCrosscheck:[18,22]};
}
module.exports={subset,check};
if(require.main===module)console.log(JSON.stringify(check()));
