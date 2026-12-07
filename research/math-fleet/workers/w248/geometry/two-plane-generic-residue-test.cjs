'use strict';
function isTwoPlaneGeneric(n,g) {
 const [a,b,c,d]=g;
 const zero=(a+d)%n===0,equal=a===d;
 if(zero===equal)return null;
 const eta=equal?1:-1,m=(v,p)=>(v%p+p)%p;
 const pset=[];let t=n;for(let p=2;p*p<=t;p++)if(t%p===0){while(t%p===0)t/=p;if(p>=5)pset.push(p);}if(t>=5)pset.push(t);
 const neis=[[b,-a,d,-c],[a,b+a,c,d+c],[a,b-a,c,d-c],[-c,-d,a,b],[a+c,b+d,c,d],[a-c,b-d,c,d]];
 for(const p of pset){
  const z=equal?-b-c:b-c;
  if([a,c,z,z-a,z+a].some(v=>m(v,p)===0))continue;
  const other=-eta;
  if(neis.some(([aa,bb,cc,dd])=>[bb+other*cc,aa-other*dd+cc,aa-other*dd-cc].some(v=>m(v,p)===0)))continue;
  return {p,eta};
 }
 return null;
}
module.exports={isTwoPlaneGeneric};
