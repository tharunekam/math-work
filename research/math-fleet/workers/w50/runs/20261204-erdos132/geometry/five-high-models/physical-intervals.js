'use strict';
const {S,int,frac,minus,radical}=require('../six-higher-model-nine-real-census.js'),{square,zadd,zmul,ck,quadrant}=require('../six-higher-model-one-real-intervals.js');
const {partition}=require('./canonical-observers.js'),{geometry}=require('./real-hosts.js');
const Z=[int(0),int(0)],lift=c=>[int(BigInt(c)),int(0)],zero=q=>q.every(([lo,hi])=>lo<=0n&&hi>=0n);
function evaluate(P,z){let q=Z;for(let j=P.length-1;j>=0;j--)q=zadd(zmul(q,z),P[j]);return q;}
function physicalBatch(model,supports,fieldRows,maxDepth=32,options={}){
 const b=options.bank??partition(model),min=options.min??(model===0?8:4),geometryFor=options.geometry??geometry,final=[];
 for(const r of fieldRows){if(!r.survivor.length)continue;const host=supports[r.i],samples=[];let upper=0,visited=0,discarded=0;const unresolved=[];
 for(const box of host.realBoxes){const T=box.split(',').map(BigInt),co=frac(T,2n),si=radical(minus(int(1),square(co)));if(!si)continue;
  const W=[ck(BigInt(r.scale),co),ck(BigInt(r.scale),si)],grade=geometryFor(model,T);
  for(const part of r.survivor){if(!zero(evaluate(part.f.map(lift),W)))continue;
   const atoms=[...part.atoms];if(part.wild.length>=min)atoms.push({ids:part.wild,p:null});
   for(const atom of atoms){const poly=atom.p?.map(q=>evaluate(q.map(lift),W)),count=atom.ids.length;
    function go(lo,hi,k,d){
     const V=quadrant(lo,hi,k);visited++;
     if(poly&&!zero(evaluate(poly,V))){discarded++;return;}
     if(d>=10){const g=grade(V,b,atom.ids);if(g.upper!==undefined&&g.upper<12){upper=Math.max(upper,g.upper);return;}
      if(d>=maxDepth){unresolved.push({box,k,lo:String(lo),hi:String(hi),p:atom.p,ids:atom.ids,grade:g});return;}}
     const m=(lo+hi)>>1n;go(lo,m,k,d+1);go(m,hi,k,d+1);
    }
    for(let k=0;k<4;k++)go(0n,S,k,0);
   }
  }
 }final.push({i:r.i,upper,visited,discarded,unresolved});}
 return final;
}
module.exports={physicalBatch};