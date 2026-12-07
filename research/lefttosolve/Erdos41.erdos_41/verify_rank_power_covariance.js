'use strict';
const assert=require('node:assert/strict');
function run(){
 const A=[0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826];
 const n=BigInt(A.length),C=new Map;let words=0;
 for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++)for(let l=k+1;l<A.length;l++){
  const t=[i+1,j+1,k+1,l+1];if(t.filter(a=>a%2===0).length!==2)continue;
  const s=t.reduce((v,x)=>v+A[x-1],0),g=[1,2,3].map(p=>t.reduce((v,x)=>v+BigInt(x)**BigInt(p),0n));
  if(!C.has(s))C.set(s,[]);C.get(s).push(g);words++;
 }
 const gcd=(a,b)=>b===0n?a:gcd(b,a%b);let lcm=1n;
 for(const v of C.values()){const r=BigInt(v.length);lcm=lcm/gcd(lcm,r)*r}
 const M=Array.from({length:3},()=>Array(3).fill(0n));let pairs=0;
 for(const v of C.values())for(let i=0;i<v.length;i++)for(let j=0;j<i;j++){
  pairs++;const u=v[i].map((x,k)=>x-v[j][k]);
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)M[a][b]+=lcm/BigInt(v.length)*u[a]*u[b];
 }
 const det=m=>m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);
 const d2=M[0][0]*M[1][1]-M[0][1]**2n,d3=det(M);assert(M[0][0]>0n&&d2>0n&&d3>0n);
 return {sites:Number(n),wordComposition:[2,2],words,physicalColumns:C.size,unorderedSameSumPairs:pairs,lcm:String(lcm),unscaledMatrix:M.map(r=>r.map(String)),leadingPrincipalMinors:[M[0][0],d2,d3].map(String),entryDenominator:"lcm*words*n^(i+j), with i and j running from 1 to 3"};
}
if(typeof module!=='undefined' && module.exports){module.exports=run;if(require.main===module)console.log(JSON.stringify(run(),null,2));}