"use strict";
const {makeBoxCaps,wronskianBox,weilBox}=require("./torus-characteristic-bounds.js");
const {torusLimit}=require("./torus-fiber-caps.js");
function compareFullMasks(groups){
 const cap=makeBoxCaps(),rows=[],totals={bulk:[0,0,0],exact:[0,0,0,0,0]};
 for(const g of groups){const D=g.support.reduce((a,b)=>a*b,1);
  for(const m of g.modes)for(const j of [0,1])for(const [p,exact] of [[m.lower,false],...m.hits.map(p=>[p,true])]){
   function old(A){let z=Math.min(D,torusLimit(A,D,p),Math.floor(torusLimit(2*m.mode*D,D,p)/2));
    if(m.mode===3&&j)z=Math.min(z,Math.floor(torusLimit(A,3*D,p)/2),Math.floor(torusLimit(2*m.mode*D,3*D,p)/4));return z;}
   const a=old(D),b=m.mode===1?2*a:Math.min(2*a,old(3*D)),v=cap(D,D,m.mode,j,p,exact),w=cap(D,D,m.mode,j,p,false);
   if(v.side>a||v.joint>b)throw Error("full mask bound regression");const t=exact?totals.exact:totals.bulk;t[0]++;t[1]+=Number(v.side<a);t[2]+=Number(v.joint<b);
   if(exact){t[3]+=Number(v.side<w.side);t[4]+=Number(v.joint<w.joint);}
   rows.push([g.support,m.mode,j,exact?String(p):"bulk",a,b,v.side,v.joint,w.side,w.joint]);}}
 return {totals,rows};
}
function pow(a,n,p){let z=1;while(n){if(n%2)z=z*a%p;a=a*a%p;n=Math.floor(n/2);}return z;}
function prime(n){for(let q=2;q*q<=n;q++)if(n%q===0)return false;return n>=2;}
function factors(n){const f=[];for(let q=2;q*q<=n;q++)if(n%q===0){f.push(q);while(n%q===0)n/=q;}if(n>1)f.push(n);return f;}
function auditPoints(){
 const cap=makeBoxCaps(),orders=[101,143,221,299,437,713,1001],observed=[];let pointPairs=0,parityTests=0;
 for(const D of orders){let p;for(let t=48;;t++){p=6*t*D+1;if((p%5===1||p%5===4)&&prime(p))break;}
  const fs=factors(p-1);let g=2,c=1;while(fs.some(q=>pow(g,(p-1)/q,p)===1))g++;while(c*c%p!==5)c++;
  for(const mode of [1,3]){const n=mode*D,gamma=pow(g,(p-1)/n,p),P=Array.from({length:n},(_,i)=>pow(gamma,i,p));
   const inv=i=>P[(n-i)%n],xs=[1,2].map(h=>Array.from({length:D},(_,a)=>{const e=(3*a+h)%n;return ((c*(P[e]-inv(e))%p)+p)%p;}));
   for(const d of [...new Set([D,...factors(D)])])for(let j=0;j<6;j++){
    const b0=d===D?0:2,ys=Array.from({length:d},(_,v)=>{const t=(6*(b0+D/d*v)+j)%n;return (P[t]+inv(t))%p;});
    const counts=[new Uint32Array(p),new Uint32Array(p)];for(let i=0;i<2;i++)for(const x of xs[i])for(const y of ys){const s=x+y;counts[i][s>=p?s-p:s]++;}
    let a=0,b=0;for(let s=0;s<p;s++){const l=counts[0][s],r=counts[1][s];a=Math.max(a,l,r);b=Math.max(b,l+r);
     if(mode===3&&d===D&&j%3===0){if(l%2&&r%2)throw Error("joint parity");parityTests++;}}
    const v=cap(D,d,mode,j,p,true);if(a>v.side||b>v.joint)throw Error("indexed fiber bound");
    pointPairs+=2*D*d;observed.push([D,p,mode,d,j,a,b,v.side,v.joint]);
   }
  }
 }
 return {orders,observed,pointPairs,parityTests};
}
module.exports={compareFullMasks,auditPoints};
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
 const a=compareFullMasks(read("torus-split-16384.json").groups),b=auditPoints();
 if(JSON.stringify(a)!==JSON.stringify(read("torus-full-mask-comparison.json"))||JSON.stringify(b)!==JSON.stringify(read("torus-indexed-check.json")))throw Error("finite-field replay");
 console.log(a.totals,b.pointPairs,b.parityTests);}
