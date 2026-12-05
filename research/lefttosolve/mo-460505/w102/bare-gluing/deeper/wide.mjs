import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

// The conditional bridge search below extends W102's d394752b fragment detector.
// Translation model on F_3^7. A pair [r,d] supplies the invariant sum of the block on difference r.
function vectorAlgebra() {
  const n=2187, low=27;
  const block=(x,y,len)=>{let t=0;for(let p=1;p<len;p*=3)t+=p*((Math.floor(x/p)+Math.floor(y/p))%3);return t};
  const small=Array.from({length:low},(_,i)=>Uint8Array.from({length:low},(_,j)=>block(i,j,low)));
  const large=Array.from({length:81},(_,i)=>Uint8Array.from({length:81},(_,j)=>block(i,j,81)));
  const plus=new Uint16Array(n*n),minus=new Uint16Array(n*n),neg=new Uint16Array(n);
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)plus[n*i+j]=low*large[Math.floor(i/low)][Math.floor(j/low)]+small[i%low][j%low];
  for(let i=0;i<n;i++)neg[i]=plus[n*i+i];
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)minus[n*i+j]=plus[n*i+neg[j]];
  return {n,plus,minus,neg};
}
function fragmentIntersections(alg, row) {
  const {n,plus,minus}=alg;
  const add=(a,b)=>plus[n*a+b],sub=(a,b)=>minus[n*a+b];
  const D=new Int16Array(n).fill(-1), known=[];
  for (const [d,v] of row.defects) {D[d]=v;known.push(d);}
  function nonlinear(a,b,c) {
    const t=add(a,add(b,c));
    return (D[sub(a,b)]>=0&&D[sub(a,b)]!==t)||(D[sub(b,c)]>=0&&D[sub(b,c)]!==t)||(D[sub(c,a)]>=0&&D[sub(c,a)]!==t);
  }
  function norm(a,b,c) {
    let key=n*n,at=0;
    const one=(x,y,z)=>{let u=sub(y,x),v=sub(z,x);const val=u<v?u*n+v:v*n+u;if(val<key){key=val;at=x;}};
    one(a,b,c);one(b,c,a);one(c,a,b);
    return [key,at];
  }
  const marks=new Uint32Array(n); let tick=0;
  function closure(seeds,limit=28) {
    tick++;const pts=seeds.slice();
    for(const x of pts)marks[x]=tick;
    for(let i=0;i<pts.length && pts.length<limit;i++)for(let j=0;j<i && pts.length<limit;j++) {
      const x=pts[i],y=pts[j],d=D[sub(x,y)];
      if(d<0)continue;
      const z=sub(d,add(x,y));
      if(marks[z]!==tick){marks[z]=tick;pts.push(z);}
    }
    return pts;
  }
  const reps=new Set(),fragments=[];
  const canonicalSets=new Set();
  for(let i=0;i<known.length;i++)for(let j=0;j<i;j++){
    const [a,b]=[known[j],known[i]];
    if(!nonlinear(0,a,b))continue;
    const [key]=norm(0,a,b);
    if(reps.has(key))continue;reps.add(key);
    const seeds=[0,Math.floor(key/n),key%n],pts=closure(seeds);
    if(pts.length>=28)return {conflict:{type:'direct-oversize',first:seeds},fragment_orbits:fragments.length};
    if(pts.length<4)continue;
    let signature;
    for(const origin of pts){const translated=pts.map(p=>sub(p,origin)).sort((a,b)=>a-b).join(','); if(signature===undefined||translated<signature)signature=translated;}
    if(canonicalSets.has(signature))continue;canonicalSets.add(signature);
    fragments.push({seeds,pts});
  }


  // For each translation-normal form of an as yet unassigned triple, keep
  // fragments containing it. A pair whose union exceeds 27 forces its sum.
  const triples=new Map(),forced=new Map(),proofs=[];
  fragments.sort((a,b)=>b.pts.length-a.pts.length);
  // A triangle whose prescribed third point differs from its proposed third
  // point is noncollinear in every completion of this partial operation.
  // Match such a triple inside a proved triangle fragment against translations
  // of other fragments. Conditional on the current points lying in a plane,
  // the two triangle hulls are the same 27-point plane, so the entire fragment
  // belongs there. The verifier reconstructs each such containment separately.
  const bridges=new Map();
  for(let id=0;id<fragments.length;id++){
    const pts=fragments[id].pts;
    for(let i=2;i<pts.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
      const [a,b,c]=[pts[k],pts[j],pts[i]];
      const [key,at]=norm(a,b,c);
      let group=bridges.get(key);
      if(!group){group=[];bridges.set(key,group);}
      const anchors=add(a,add(b,c))===0?[a,b,c]:[at];
      for(const z of anchors)group.push(id*n+z);
    }
  }
  let conditionalTrials=0, bridgeLookups=0;
  function conditional(seedPoints){
    let pts=closure(seedPoints);
    const steps=[];
    if(pts.length>=28)return steps;
    if(pts.length<5||conditionalTrials>=60000||bridgeLookups>=14000000)return null;
    conditionalTrials++;
    const examined=new Set();
    for(let step=0;step<6;step++){
      const present=new Set(pts);let changed=false;
      search:for(let i=2;i<pts.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
        const a=pts[k],b=pts[j],c=pts[i];
        const rigid=nonlinear(a,b,c);
        const [key,at]=norm(a,b,c),record=bridges.get(key);
        if(!record)continue;
        const anchors=add(a,add(b,c))===0?[a,b,c]:[at];
        for(const z of anchors)for(const packed of record){
          if(++bridgeLookups>14000000)return null;
          const id=Math.floor(packed/n), shift=sub(z,packed%n), tag=id*n+shift;
          if(examined.has(tag))continue;
          const f=fragments[id], copy=f.pts.map(p=>add(shift,p));
          if(!copy.includes(a)||!copy.includes(b)||!copy.includes(c))continue;
          const intersection=copy.filter(p=>present.has(p));
          if(!rigid&&intersection.length<4)continue;
          examined.add(tag);
          if(intersection.length===copy.length)continue;
          steps.push({seed:f.seeds.map(p=>add(shift,p)),shared:rigid?[a,b,c]:intersection.slice(0,4)});
          pts=closure([...new Set([...pts,...copy])]);
          if(pts.length>=28)return steps;
          changed=true;break search;
        }
      }
      if(!changed)return null;
    }
    return null;
  }
  function checkPair(id,other,shift,tri){
    const active=fragments[id],p=active.pts,q=fragments[other];
    if(p.length+q.pts.length<8)return null;
    const translated=q.pts.map(x=>add(x,shift));
    if(!tri.every(x=>translated.includes(x)))return null;
    const intersection=translated.filter(x=>p.includes(x));
    const combined=[...new Set([...p,...translated])];
    if(combined.length===Math.max(p.length,q.pts.length))return null;
    const via=conditional(combined);
    if(via===null)return null;
    const witness={first:active.seeds,second:q.seeds.map(x=>add(x,shift)),shared:tri.slice(),glue:via};
    if(intersection.length>=4){witness.shared=intersection.slice(0,4);return {type:'four-shared',witness};}
    const [a,b,c]=tri,defect=add(a,add(b,c));
    const dirs=[sub(a,b),sub(a,c),sub(b,c)].map(x=>Math.min(x,alg.neg[x]));
    let fresh=false;
    for(const d of dirs){
      if(forced.has(d)&&forced.get(d).defect!==defect)
        return {type:'inconsistent-defect',direction:d,certificates:[forced.get(d).witness,witness]};
      if(!forced.has(d)){forced.set(d,{defect,witness});fresh=true;}
    }
    if(fresh)proofs.push(witness);
    return null;
  }
  for(let id=0;id<fragments.length;id++){
    const p=fragments[id].pts;
    for(let i=2;i<p.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
      const a=p[k],b=p[j],c=p[i];
      const diffs=[sub(a,b),sub(b,c),sub(a,c)], total=add(a,add(b,c));
      if(diffs.every(d=>D[d]===total))continue;
      const [key,at]=norm(a,b,c);
      let previous=triples.get(key);
      if(!previous){previous=[];triples.set(key,previous);}
      const anchors=add(a,add(b,c))===0?[a,b,c]:[at];
      for(const anchor of anchors)for(const packed of previous){
        const oldId=Math.floor(packed/n);
        if(p.length+fragments[oldId].pts.length<8)break;
        const conflict=checkPair(id,oldId,sub(anchor,packed%n),[a,b,c]);
        if(conflict)return {conflict,fragment_orbits:fragments.length};
      }
      for(const anchor of anchors)previous.push(id*n+anchor);
    }
  }
  return {conditional_trials:conditionalTrials,bridge_lookups:bridgeLookups,fragment_orbits:fragments.length,forced:[...forced].map(([d,info])=>[d,info.defect]),evidence:proofs};
}

export function searchForcedIntersections(defects, algebra=vectorAlgebra()) {
  const n=algebra.n;
  const values=new Map(defects);
  if(defects.length!==values.size || values.has(0))throw new Error('Repeated or zero difference');
  for(const [d,t] of values)if(!Number.isInteger(d)||d<=0||d>=n||!Number.isInteger(t)||t<0||t>=n||values.get(algebra.neg[d])!==t)throw new Error('Invalid directed defect table');
  return fragmentIntersections(algebra,{defects});
}

export {vectorAlgebra};

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  if(process.argv.length!==3)throw new Error('Usage: node find-forced-intersections.mjs assigned-defects.json');
  const input=JSON.parse(readFileSync(process.argv[2],'utf8'));
  console.log(JSON.stringify(searchForcedIntersections(input.defects || input),null,2));
}
