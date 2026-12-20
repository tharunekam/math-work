// Exact per-half deficit radius, with independent matrix endpoint check.
import {readFileSync} from 'node:fs';
function compute(src,graph){
 const K=1000000n, rows=src.split("\n").filter(s=>s.trim().startsWith("⟨")&&s.includes("#[")&&s.split("#[").length===3);
 if(rows.length!==524)throw Error("row count");
 const A=Array.from({length:16},()=>Array(16).fill(0n));
 for(const [i,j] of graph.edges){if(i>=j||A[i][j])throw Error("edge");A[i][j]=A[j][i]=1n}
 function half(n,t){
  if(t.length!==16||t.some(x=>x<0n)||2n*t.reduce((a,b)=>a+b,0n)!==n)throw Error("half");
  const d=Array(16).fill(0n);let e=0n;
  for(const [i,j] of graph.edges){d[i]+=t[j];d[j]+=t[i];e+=2n*t[i]*t[j]}
  const S=d.reduce((a,b)=>a>b?a:b)-d.filter((_,i)=>t[i]>0n).reduce((a,b)=>a<b?a:b);
  const good=k=>25n*(e*K*K+2n*S*k*n*K+k*k*n*n)<=n*n*K*K;
  let lo=0n,hi=K/2n+1n;const usable=good(0n);
  if(usable){while(hi-lo>1n){const m=(hi+lo)/2n;if(good(m))lo=m;else hi=m}}
  // Independent matrix evaluation and direct polynomial inequality at both endpoints.
  const dm=A.map(row=>row.reduce((v,a,j)=>v+a*t[j],0n));
  const em=dm.reduce((v,a,j)=>v+a*t[j],0n);
  let sm=0n;for(let i=0;i<16;i++)for(let j=0;j<16;j++)if(t[j]>0n&&dm[i]-dm[j]>sm)sm=dm[i]-dm[j];
  const test=k=> n*n*K*K-25n*em*K*K-50n*sm*k*n*K-25n*k*k*n*n;
  if(em!==e||sm!==S||(test(0n)>=0n)!==usable||(usable&&(test(lo)<0n||(lo<K/2n&&test(lo+1n)>=0n))))throw Error("independent endpoint check");
  return {energy:e.toString(),spread:S.toString(),usable,deficitUnits:Number(lo)};
 }
 const out=rows.map((line,index)=>{const a=line.match(/\d+/g).map(BigInt);if(a.length!==33||a[0]<=0n)throw Error("shape");const n=a[0],left=half(n,a.slice(1,17)),right=half(n,a.slice(17));if(!left.usable&&!right.usable)throw Error("no usable half");return {index,n:n.toString(),left,right,radiusUnits:2*(left.deficitUnits+right.deficitUnits)}});
 const counts={};for(let b=10000;b<=100000;b+=10000)counts[b]=out.filter(x=>x.radiusUnits>=b).length;
 return {denominator:Number(K),rows:out,counts,minimum:out.reduce((a,b)=>a.radiusUnits<=b.radiusUnits?a:b),maximum:out.reduce((a,b)=>a.radiusUnits>=b.radiusUnits?a:b),unusableHalves:out.reduce((a,b)=>a+Number(!b.left.usable)+Number(!b.right.usable),0)};
}
console.log(JSON.stringify(compute(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8'))),null,2));
