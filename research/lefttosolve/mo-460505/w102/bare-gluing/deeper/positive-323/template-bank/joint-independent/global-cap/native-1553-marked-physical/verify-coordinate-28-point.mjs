export function sampleNativeData(catalogue,fixed) {
  const N=2187,A=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
  for(let x=0;x<N;x++)for(let y=0;y<N;y++)A[N*x+y]=(x+y)%3+3*A[N*(x/3|0)+(y/3|0)];
  const add=(x,y)=>A[N*x+y],sub=(x,y)=>add(x,opp[y]);
  for(let x=0;x<N;x++){opp[x]=add(x,x);rep[x]=Math.min(x,opp[x]);}
  const occupied=new Set([1]),D=new Int16Array(N).fill(-1),initial=[];
  const point=(i,p)=>3*catalogue.rows[i].reduce((v,a)=>3*v+a,0)+(catalogue.phases[i]+p)%3;
  function line(d,t){if(D[d]>=0&&D[d]!==t)throw Error('conflicting geometry');D[d]=D[opp[d]]=t;}
  line(1,0);
  for(const[i,j,k]of catalogue.specification) {
    const x=point(i,0),y=point(j,0),z=point(k,1),t=add(x,add(y,z));
    const axes=[rep[sub(y,x)],rep[sub(z,x)],rep[sub(z,y)]],hole=rep[t];initial.push({axes,hole,t});
    for(const d of [...axes,hole]){if(occupied.has(d))throw Error('intersecting original native supports');occupied.add(d);}
    for(const d of axes)line(d,t);
  }
  const hosts=[];
  for(const [support,id] of fixed){
    const {axes,hole,t}=initial[support],U=[0,...axes,hole,...axes.map(d=>opp[d]),opp[hole]],seen=new Set(U),templates=[];
    for(let x=1;x<N;x++)if(!seen.has(x)){
      const coset=U.map(u=>add(x,u)),outer=coset.map(p=>rep[p]);
      for(const v of coset){seen.add(v);seen.add(opp[v]);}
      if(outer.some(v=>occupied.has(v)))continue;
      for(const v of axes)for(const a of outer)templates.push([v,a,outer]);
    }
    templates.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    const bit=id-1,[v,a,outer]=templates[bit>>2],signA=bit&2?opp[a]:a,signV=bit&1?opp[v]:v;
    const second=[hole,rep[add(hole,a)],rep[sub(hole,a)]],third=[a,rep[add(a,v)],rep[sub(a,v)]],used=new Set([...axes,...second,...third]),short=outer.filter(q=>!used.has(q));
    if(short.length!==4)throw Error('invalid local design');
    const cells=[...axes.map(d=>[d,t]),...second.map(d=>[d,signA]),...third.map(d=>[d,signV]),...short.map(d=>[d,0])].sort((a,b)=>a[0]-b[0]);
    for(const [d,q]of cells)line(d,q);
    hosts.push({support,id,cells,space:cells.map(p=>p[0]),short});
  }
  return {N,n:N,add,sub,rep,opp,D,hosts,initial};
}

export function verifyPhysicalSeedCertificate(g,fragment0,certificate) {
 const N=2187,D=g.D,powers=[1,3,9,27,81,243,729];
 const add=(a,b)=>powers.reduce((s,p)=>s+((Math.floor(a/p)%3+Math.floor(b/p)%3)%3)*p,0);
 const neg=a=>add(a,a),sub=(a,b)=>add(a,neg(b)),eqSet=(a,b)=>a.length===b.length&&new Set(a).size===a.length&&a.every(v=>b.includes(v));
 const assert=(b,m)=>{if(!b)throw Error(m);},joint=(a,b)=>{const t=D[sub(a,b)];return t<0?-1:sub(t,add(a,b));};
 function noncol(T){if(new Set(T).size!==3)return false;return T.some((p,i)=>{const a=T[(i+1)%3],b=T[(i+2)%3],z=joint(a,b);return z>=0&&z!==p;});}
 function closed(seed) {
   assert(noncol(seed),'seed collinearity');const s=new Set(seed);
   for(let k=0;k<28;k++){
     const before=s.size,a=[...s].sort((x,y)=>y-x);for(let j=1;j<a.length;j++)for(let i=0;i<j;i++){const z=joint(a[j],a[i]);if(z>=0)s.add(z);}
     assert(s.size<=27,'expected a small independently generated source');
     if(s.size===before)return [...s];
   }throw Error('small source failed to stabilize');
 }
 function node(b) {
   if(b.base){const out=apply(node(b.base),b.operations);assert(eqSet([...out],b.P),'derived donor mismatch');return new Set(b.P);}
   const q=b.source;let orig;
   if(q.kind==='original plane')orig=fragment0;
   else if(q.kind==='vector coset'){const h=g.hosts.find(m=>m.support===q.model[0]&&m.id===q.model[1]);assert(h,'missing assumed vector plane');orig=[0,...h.space,...h.space.map(neg)];}
   else if(q.kind==='closed seed')orig=closed(q.points);
   else throw Error('unrecognized source');
   assert(eqSet(orig.map(x=>sub(x,b.normalizing_origin)),b.P),'translated source mismatch');return new Set(b.P);
 }
 function apply(known,ops){
   for(const o of ops){
     if(o.kind==='join'){const[a,b,z]=o.points;assert(a!==b&&known.has(a)&&known.has(b)&&joint(a,b)===z,'false signed join');known.add(z);continue;}
     assert(o.kind==='glue','unexpected operation');const shifted=new Set([...node(o.donor)].map(x=>add(x,o.translate)));
     assert(noncol(o.shared)&&o.shared.every(x=>known.has(x)&&shifted.has(x)),'unjustified equality');
     for(const z of o.added){assert(shifted.has(z),'donor point missing');known.add(z);}
   }
   return known;
 }
 let hull;
 if(certificate.type==='direct'){
   assert(noncol(certificate.seed),'expected a noncollinear seed');hull=apply(new Set(certificate.seed),certificate.joins.map(points=>({kind:'join',points})));
 }else{hull=apply(node(certificate.base),certificate.operations);}
 assert(certificate.points.length>=28&&new Set(certificate.points).size===certificate.points.length&&certificate.points.every(p=>hull.has(p)),'capacity contradiction missing');
 return {verified:true,physical_points:certificate.points.length,supports:g.hosts.map(m=>[m.support,m.id])};
}

import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const r=JSON.parse(readFileSync(process.argv[2],'utf8'));
 const covered=[];
 for(const x of r.coordinate_certificates){const g=sampleNativeData(r.catalogue,[...r.fixed,[r.compulsory_third_support,x.id]]);if(JSON.stringify(g.hosts[2].cells)!==JSON.stringify(x.table))throw Error('signed native table differs');verifyPhysicalSeedCertificate(g,r.original_plane,x.certificate);covered.push(x.id);}
 const all=[...covered,...Object.keys(r.other_exact_certificates).map(Number)].sort((a,b)=>a-b);
 if(JSON.stringify(all)!==JSON.stringify(r.parent_signed_ids))throw Error('incomplete partition');
 console.log(JSON.stringify({explicit_28_point_proofs:covered,other_archived_exclusions:Object.keys(r.other_exact_certificates).map(Number),covered:all.length}));
}
