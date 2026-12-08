'use strict';
const H=require('./three-old-subsets.js'),A=require('./swapping-axis-support.js'),P=require('../five-chord/projection.js'),St=require('../five-chord/sturm.js'),{inSector}=require('./subset-census.js'),{parse}=require('../five-chord/group-palettes.js');
function list(){
 const rs=A.angleFactors(),fs=new Set([...rs.raw,...H.angles(H.pool())]),roots=new Map(),unit=1n<<72n;let count=0;
 for(const f of fs){const p=parse(f);for(const q of St.realRoots(p)){
   if(!inSector(p,q))continue;if(q.count!==1)throw Error('root not isolated');count++;
   if(roots.has(q.l)){const z=roots.get(q.l),g=P.gcd(p,parse(z.f));
     if(g.length<2)throw Error('increase root precision');const seq=St.sturm(g);
     if(St.variation(seq,BigInt(q.l),unit)<=St.variation(seq,BigInt(q.h),unit))throw Error('increase dyadic precision');
     z.f=P.key(g);
   }else roots.set(q.l,{f,l:q.l,h:q.h,count:q.count});
 }}
 return {curves:rs.curves,constantDistances:rs.known,rawPolynomials:rs.raw.length,rootOccurrences:count,roots:[...roots.values()]};
}
module.exports={list};
