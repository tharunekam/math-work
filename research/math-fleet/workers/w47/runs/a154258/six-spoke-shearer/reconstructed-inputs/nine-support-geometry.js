"use strict";
const {makeBoxCaps}=require("./torus-characteristic-bounds.js");
const P=[7,11,13,17,19,23,29,31];
function logFloor(n){return BigInt(n.toString(2).length-1);}
function logSum(q,first,k){
 if(!k)return 0n;const last=first+k-1n;let sum=0n;
 for(let v=2n;v<=q*last+1n;v*=2n){const at=(v-1n+q-1n)/q,lo=at<first?first:at;if(lo<=last)sum+=last-lo+1n;}
 return sum;
}
function unseen(D,phi,m,B,hits){
 const step=2n*BigInt(m*D),at=BigInt(B/2+1),energy=20n+7n*BigInt(phi)*(m===3?2n:1n)-10n*hits.reduce((s,p)=>s+logFloor(BigInt(p)),0n);
 if(energy<0n)throw Error("known factors exceed the energy");
 let lo=0n,hi=energy/(10n*logFloor(step*at+1n))+1n;
 while(hi-lo>1n){const k=(lo+hi)/2n;if(10n*logSum(step,at,k)<=energy)lo=k;else hi=k;}
 return Number(lo);
}
function tighten(z,mat,parity){if(!mat)return z;const phases=[0,1,2,3,4,5].filter(j=>(j%3===0?0:1)===parity);
 return {side:Math.min(z.side,...[Math.max(...phases.flatMap(j=>[mat[0][j],mat[1][j]]))]),
 joint:Math.min(z.joint,Math.max(...phases.map(j=>mat[0][j]+mat[1][j])))};
}
function makeNine(read){
 const original=read("spoke-37-order-ceilings-10m.json"),old=read("all-eight-frontiers.json"),width=read("support-and-singletons.json").singleton_loss;
 const singleton=read("spoke-37-fibers-core-1.json"),regions={...old},cap=makeBoxCaps(),audit=[];
 for(const p of [0,1])width[p+",37"]=[0,1].map(h=>Math.max(...[0,1,2,3,4,5].filter(j=>(j%3===0?0:1)===p).map(j=>singleton.reduce((k,z)=>k+z.phase_maxima[h][j],0))));
 const blocks=Array.from({length:8},(_,i)=>read("nine-mixed-characteristics-"+i+".json")).flat();
 if(blocks.length!==255)throw Error("missing supports");
 for(const g of blocks){
  const s=P.filter((_,i)=>g.mask&1<<i).concat(37);if(String(s)!==String(g.s))throw Error("support mismatch");
  const D=s.reduce((a,v)=>a*v,1),phi=s.reduce((a,v)=>a*(v-1),1),c=s[0],pair=s.length===2;
  const totals=[[0n,0n],[0n,0n]],report=[];
  for(const m of g.modes){
   const n=m.mode*D;let hits=m.hits.slice(),lower=m.lower,tail=unseen(D,phi,m.mode,m.multiplier,hits),extracted=[],unit=null;
   if(pair){
    const row=original.find(z=>z.core===c&&z.mode===m.mode),a=read("spoke-37-stride-16384-core-"+c+".json").find(z=>z.mode===m.mode),b=read("spoke-37-stride-65536-core-"+c+".json").find(z=>z.mode===m.mode);
    if(row.residual!==a.initial||a.residual!==b.initial||row.order!==n)throw Error("factorization chain");
    hits=row.found.concat(a.hits,b.hits).map(z=>z[0]);tail=b.cap;lower=Number(2n*BigInt(n)*BigInt(b.end_multiplier)+1n);
    extracted=read("full-core-37-extracted-"+c+".json").filter(z=>z.mode===m.mode);
    if(extracted.length!==hits.length)throw Error("missing prime profile");
    if(c===7||(c===11&&m.mode===1)||(c===13&&m.mode===1)){
     const u=read("full-core-37-fibers-"+c+"-"+m.mode+".json");
     if(u.initial!==b.residual||u.splits.length||u.leaves.length!==1||u.leaves[0].certificate.gcd!=="1")throw Error("invalid residual receipt");
     unit=u.leaves[0].profile.phase_maxima;
    }
   }
   for(const p of [0,1]){const bounds=tighten(cap(D,D,m.mode,p,lower,false),unit,p);
    let a=BigInt(tail)*BigInt(bounds.side),t=BigInt(tail)*BigInt(bounds.joint);
    for(const q of hits){const data=extracted.find(z=>z.prime===String(q));
     const v=tighten(cap(D,D,m.mode,p,q,true),data?.phase_maxima,p);a+=BigInt(v.side);t+=BigInt(v.joint);}
    totals[p][0]+=a;totals[p][1]+=t;
   }report.push({mode:m.mode,lower,tail,hits});
  }
  for(const p of [0,1]){const [a,t0]=totals[p],t=t0<=2n*a?t0:2n*a,hi=a<t?a:t,lo=t-hi;
   regions[p+"/"+s.join(",")]=(lo===hi?[[lo,hi]]:[[lo,hi],[hi,lo]]).map(v=>v.map(String));}
  audit.push({support:s,modes:report});
 }return {regions,width,audit};
}
module.exports={makeNine,logSum,unseen};
