"use strict";
const {logBounds}=require("./tangent");
const {tangent}=require("./four-block-certificate");
const natural=require("../natural-normalized-21-169.json");
const panel=require("../../research-notes/asymptotic/reflection-scale-panel.json");
const unit=100000000n, logUnit=1n<<70n;
function floor(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
function prices(profile,weights){
 const n=profile.length,k=Math.round(21*n/61),h=Math.floor(n/2),groups=[k,h-k,n-h-k,k];
 const ref=natural.rows.find(r=>r.order===n);
 const q=tangent(profile,weights,groups,ref.permanent);
 if(q.status!=="bound")throw Error("tangent failed");
 const base=floor(unit*logBounds(...q.base)[0],logUnit);
 const cost=Array.from({length:n},()=>Array(n).fill(0n));
 for(let d=1;d<n;d++){const [a,b]=q.contributions[d];for(let v=1;v<n;v++){
  cost[d][v]=floor(unit*a*logBounds(BigInt(v),BigInt(profile[d]))[0],b*logUnit);
 }}
 return {base,cost};
}
function check(w){
 const n=w.profile.length, threshold=panel.find(r=>r.n===n).finalThreshold, p=w.prefix;
 if(!Number.isSafeInteger(threshold)||threshold<=0||new Set(p).size!==p.length||p.some(d=>!Number.isInteger(d)||d<=0||d>=n))throw Error("invalid input");
 const r=w.dual,mu=BigInt(r.mu),a=r.dual_rows.map(BigInt),b=r.dual_columns.map(BigInt);
 const free=Array.from({length:n-1},(_,i)=>i+1).filter(i=>!p.includes(i));
 if(mu<0n||a.length!==free.length||b.length!==free.length)throw Error("invalid dimensions");
 const {base,cost}=prices(w.profile,w.weights);let bound=base-mu*BigInt(threshold-1),edges=0;
 for(let i=0;i<p.length;i++)bound+=cost[p[i]][i+1]+mu*BigInt((p[i]-i-1)**2);
 for(let i=0;i<free.length;i++){bound+=a[i]+b[i];for(let j=0;j<free.length;j++){
  const d=free[i],v=j+p.length+1;
  if(a[i]+b[j]>cost[d][v]+mu*BigInt((d-v)**2))throw Error("invalid dual edge");
  edges++;
 }}
 if(bound<=0n||String(bound)!==r.value)throw Error("insufficient or mismatched margin");
 return {n,prefix:p,energy_threshold:threshold,multiplier:String(mu),lower_hundred_millionths:String(bound),dual_inequalities:edges};
}
module.exports={prices,check};
if(require.main===module){const fs=require("node:fs");const records=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));for(const w of records)console.log(JSON.stringify(check(w)));}
