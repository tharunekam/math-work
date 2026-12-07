"use strict";
const S=1000000000n, P=1000000n,E=1000001n,C=256;
const checked=new WeakMap();
function demand(b,s){if(!b)throw Error(s);}
function proposal(n){
  let a=Array(n).fill(2);
  for(let t=0;t<76;t++)a=a.map((v,i)=>Math.sqrt(n*n*v/a.reduce((s,b,j)=>s+Math.abs(i-j)*b,0)));
  return a.map((v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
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
 const rows=[];
 for(let n=58;n<100;n++){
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
   demand(slack>=0n,"upper coarse cell "+[n,i,slack]);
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
    demand(gap>=0n,"unperturbed raw overlap "+[n,i,j,gap]);
    if(overlapSlack===null||gap<overlapSlack)overlapSlack=gap;
   }
  }
  const sumsq=w.reduce((v,a)=>v+a*a,0n);
  demand(100n*sumsq*E*E<=365n*N*S*S*P*P,"mean squared scale");
  let mid=null;
  if(n===61){
   demand(w[30]*P*1000000n*10000n>2541935n*S*E*10002n,"profile discrepancy");
   mid=String(w[30]);
  }
  rows.push({n,upperNumeratorSlack:String(cellSlack),commonBillionthsSlack:String(overlapSlack),trueOverlapBillionths:String(trueCommon),...(mid?{centerTrial:mid}:{})});
 }
 const result={n:[58,99],scaleDenominator:String(S),factor:"1000001/1000000",rows};
 checked.set(profile,result);return result;
}
module.exports={verify};
if(require.main===module){console.log(JSON.stringify(verify(require(require('path').resolve(process.argv[2]))),null,2));}
