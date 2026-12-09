'use strict';
const {descriptor}=require('./bank-descriptor.js'),{grade}=require('../rigid-three-physical/quadratic-pin-incidence.js');
function generic(model,M,start,captureOrder,exportGuards=false){
 const sample={t:start.t},z=descriptor(model,M,sample),K=z.K,{F,add,sub,mul,div,zero}=K,O=F(1),Z=F(0),MapQ=new Map();
 const key=f=>f.map(t=>t.toJSON()).join(' ; ');
 for(let f of z.coordinates){
  if(f.length===3&&zero(sub(mul(f[1],f[1]),mul(F(4),f[0]))))f=[div(f[1],F(2)),O];MapQ.set(key(f),f);
 }
 const A=[...MapQ.values()],p=start.p,w=start.w,mod=a=>((a%p)+p)%p;
 function power(a,n){let b=1;for(a=mod(a);n;n=Math.floor(n/2)){if(n%2)b=mod(b*a);a=mod(a*a);}return b;}
 const inv=a=>{if(!mod(a))throw Error('denominator');return power(a,p-2);};
 function exact(a,b){
  if(a.length>b.length)[a,b]=[b,a];
  const x=a.length===2?sub(Z,a[0]):zero(sub(a[1],b[1]))?null:div(sub(b[0],a[0]),sub(a[1],b[1]));
  if(x===null)return false;
  const ev=f=>f.slice().reverse().reduce((s,q)=>add(mul(s,x),q),Z);
  return zero(ev(a))&&zero(ev(b));
 }
 for(let l=0;l<100;l++){
  sample.t=mod(start.t+l*8399);let projected;
  try{projected=A.map(f=>f.map(q=>K.specialize(q,w,p,mod,inv)));}catch(e){if(e.message==='denominator')continue;throw e;}
  let good=true,cnt=0;
  for(let i=0;i<A.length&&good;i++){
   const g=projected[i];if(g.length===3&&!mod(g[1]*g[1]-4*g[0])){good=false;break;}
   for(let j=0;j<i;j++){
    let a=g,b=projected[j];if(a.length>b.length)[a,b]=[b,a];
    if(a.length===2&&b.length===2){if(a[0]===b[0]){good=false;break;}continue;}
    let x;if(a.length===2)x=mod(-a[0]);else{const d=mod(a[1]-b[1]);if(!d){if(a[0]===b[0]){good=false;break;}continue;}
     const n=mod(b[0]-a[0]);if(mod(mod(n*n)+mod(a[1]*n)*d+mod(a[0]*d)*d))continue;x=mod(n*inv(d));}
    if(mod(x*x+b[1]*x+b[0]))continue;if(!exact(A[i],A[j])){good=false;break;}cnt++;
   }
  }
  if(!good)continue;
  const r=grade(model,[],{prime:p,phase:w},K,true,false,{oldCount:4,explicitPins:z.pins,pinBudget:4,fastSquareRoot:true,captureOrder});
  return {model,p,w,phase:sample.t,coordinateClasses:A.length,certifiedRootOverlaps:cnt,
   bank:r,branchGuardCount:K.tests.size,denominatorCount:K.poles.size,...(exportGuards?{angularGuards:[...new Map([...K.tests.values(),...K.poles.values()].map(a=>{const q=K.P.mon(a);return [K.P.key(q),q];})).values()]}:{})};
 }
 throw Error('no faithful latitude in deterministic sample');
}
module.exports={generic};

