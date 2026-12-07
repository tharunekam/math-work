"use strict";
const S=1000000000n, P=1000000n,E=1000001n,C=256;
const checked=new WeakMap();
function demand(b,s){if(!b)throw Error(s);}
function proposal(n){
  let a=Array(n).fill(2);
  for(let t=0;t<76;t++)a=a.map((v,i)=>Math.sqrt(n*n*v/a.reduce((s,b,j)=>s+Math.abs(i-j)*b,0)));
  return a.map((v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}
// Direct normalized entry ceiling for every interpolation amplitude theta in [0,1].
function entrySlack(n,w,U){
 const bands=Array.from({length:n},()=>0n), coarse=Array(256).fill(0n);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const product=w[i]*w[j];if(product>bands[i-j])bands[i-j]=product;
 }
 for(let i=0;i<256;i++)for(let j=0;j<=i;j++){
  const product=U[i]*U[j];if(product>coarse[i-j])coarse[i-j]=product;
 }
 const N=BigInt(n),K=1000n,D=256n;
 let minGap=null;
 for(let k=0n;k<K;k++){
  let hi=0n,lo=0n;
  for(let d=1;d<n;d++){
   const cap=(N-1n)*K,raw=BigInt(d)*K+(k+1n)*N;
   const v=bands[d]*(cap<raw?cap:raw);if(v>hi)hi=v;
  }
  for(let d=0;d<256;d++){
   const cap=D*K,raw=BigInt(d+1)*K+k*D;
   const v=coarse[d]*(cap<raw?cap:raw);if(v>lo)lo=v;
  }
  // actual <= hi*c^2/(S^2 n K). legacy >= lo/[.999800 P^2 D K].
  const ceil=(a,b)=>(a+b-1n)/b;
  const gap=lo*S*P/(999800n*P*P*D*K)-ceil(hi*E*E*S,P*P*S*S*N*K);
  demand(gap>=0n,"entry grid at "+[n,k,gap]);
  if(minGap===null||gap<minGap)minGap=gap;
 }
 return minGap;
}
function verify(profile){
 if(checked.has(profile))return checked.get(profile);
 demand(profile.cells===4096&&profile.units===1000000&&profile.values.length===4096,"profile format");
 const p=profile.values.map(BigInt),u=[],l=[];
 for(let i=0;i<C;i++){
  const cell=p.slice(16*i,16*i+16);
  u[i]=cell.reduce((a,b)=>a>b?a:b)+480n;l[i]=cell.reduce((a,b)=>a<b?a:b)-480n;
 }
 const level=l.map((a,i)=>l.map((v,j)=>Number(S*a*v*BigInt(Math.max(0,Math.abs(i-j)-1))/(P*P*BigInt(C*C)))));
 const mass=level.map((a,i)=>level.map((b,j)=>BigInt(a.reduce((sum,v,k)=>sum+Math.min(v,b[k]),0))));
 // Normalized raw overlap >=1/8. Verify the endpoint-ratio implication exactly.
 const r=100000001n,s=99999999n,delta=8n*s-7n*r;
 demand(delta>0n && r*100000000n*P*P<=delta*s*E*E && r*r*P*P<=delta*100000000n*E*E,"natural scaling factor");
 demand(mass.every(row=>row.every(h=>h<=S))&&u.every(v=>v>=P),"coarse loss saturation");
 const rows=[];
 for(let n=49;n<=49;n++){
  const N=BigInt(n),w=proposal(n),den=N*N*S*S;
  const sites=w.map((_,i)=>{
   const t=(2*i+1)*C,f=Math.floor(t/(2*n));
   // Coarse cells are closed. An exact interface belongs to either cell.
   return t%(2*n)===0 && u[f-1]>u[f]?f-1:f;
  });
  const t=w.map((a,i)=>w.map((b,j)=>a*b*BigInt(Math.abs(i-j))));
  for(let i=0;i<n;i++){
   const rs=t[i].reduce((a,b)=>a+b,0n),err=rs>den?rs-den:den-rs;
   demand(err*100000000n<=den,"row residual at "+n);
  }
  let cellSlack=null,overlapSlack=null,trueCommon=null;
  for(let i=0;i<n;i++){
   demand(w[i]>0n,"positive trial");
   const f=sites[i],slack=u[f]*S*P*P-w[i]*E*999900n*P;
   demand(slack+S*P*P*1000n>=0n,"upper coarse cell plus .001");
   if(cellSlack===null||slack<cellSlack)cellSlack=slack;
   if(i){
    const high=w[i]>w[i-1]?w[i]:w[i-1], low=w[i]>w[i-1]?w[i-1]:w[i];
    demand(100n*N*(high*E*E-low*P*P)<=414n*S*E*P,"adjacent derivative of raw scales");
   }
   for(let j=0;j<=i;j++){
    let common=0n;
    for(let k=0;k<n;k++)common+=t[i][k]<t[j][k]?t[i][k]:t[j][k];
    demand(common*8n*100000000n>=den*100000001n,"normalized overlap");
    const overlapNano=common*S*P*P/(den*E*E);
    demand(overlapNano>=380000000n,"true natural overlap");
    if(trueCommon===null||overlapNano<trueCommon)trueCommon=overlapNano;
    const gap=overlapNano-mass[f][sites[j]];
    demand(gap>=2000000n,"unperturbed raw overlap "+[n,i,j,gap]);
    if(overlapSlack===null||gap<overlapSlack)overlapSlack=gap;
   }
  }
  const sumsq=w.reduce((v,a)=>v+a*a,0n);
  demand(100n*sumsq*E*E<=365n*N*S*S*P*P,"mean squared scale");

  rows.push({n,upperNumeratorSlack:String(cellSlack),commonBillionthsSlack:String(overlapSlack),trueOverlapBillionths:String(trueCommon),continuousEntryGapBillionths:String(entrySlack(n,w,u))});
 }
 const result={n:[49,49],scaleDenominator:String(S),factor:"1000001/1000000",rows};
 checked.set(profile,result);return result;
}
module.exports={verify};
if(require.main===module){console.log(JSON.stringify(verify(require(require('path').resolve(process.argv[2]))),null,2));}
