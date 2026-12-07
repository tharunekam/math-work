function developed(T,gens){
  const seen=new Map();for(const b of gens)for(const row of T){const v=b.map(x=>row[x]).sort((p,q)=>p-q);seen.set(v.join(','),v)}
  if(seen.size!==72)throw Error('72 blocks');return [...seen.values()].sort((v,w)=>v[0]-w[0]||v[1]-w[1]||v[2]-w[2]||v[3]-w[3]);
}

function verifyClassification(G,R,counts,first,second,maps,last,cyclic,binary,mixed){
 const tt=fn=>Array.from({length:32},(_,i)=>Array.from({length:32},(_,j)=>fn(i,j)));
 const blocks=new Map(),excluded=new Set(),weight=new Map();
 for(const c of mixed){const id='mixed-'+c.group+'-'+c.id;blocks.set(id,c.blocks);excluded.add(id)}
 for(const c of cyclic.classes){const id='cyclic-'+c.id;blocks.set(id,developed(tt((x,y)=>(x+y)&31),[cyclic.forced_short_orbit_base,...c.full_bases]));excluded.add(id)}
 for(const c of binary.GL_classes){const id='binary-'+c.id;blocks.set(id,developed(tt((x,y)=>x^y),c.binary_lines.map(b=>[0,...b])));excluded.add(id)}
 const actual=G.map((T,i)=>T.some((r,x)=>r.some((v,y)=>v!==T[y][x]))?i:-1).filter(i=>i>=0);
 if(G.length!==51||actual.length!==44||actual.join(',')!==counts.map(x=>x.group).join(','))throw Error('group table domains');
 const rec=counts.filter(x=>x.labelled_packings);
 if(rec.map(x=>x.group).join(',')!==R.map(x=>x.group).join(','))throw Error('missing positive groups');
 let cubic=0,degree3=0;
 const binom=n=>[1,n,n*(n-1)/2,n*(n-1)*(n-2)/6],dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 for(let s=0;s<R.length;s++){
  const q=R[s],T=G[q.group];
  if(q.group!==first[s].group||q.group!==second[s].group||q.classes.length!==first[s].classes.length||q.classes.length!==second[s].classes.length)throw Error('case alignment');
  let labelled=0;
  for(let j=0;j<q.classes.length;j++){
   const c=q.classes[j],id=q.group+'-'+j;weight.set(id,c.labelled_orbit);labelled+=c.labelled_orbit;
   blocks.set(id,developed(T,c.generators));const f=first[s].classes[j],m=second[s].classes[j];
   const need=1728-27*f.uncovered_triangles,cap=f.high_multiplicity_caps.reduce((t,x,i)=>{const n=i+14;return t+x*n*(n-8)*(n-13)/6},0);
   if(need!==f.required_cubic_lower||cap!==f.cubic_upper||f.excluded!==(cap<need))throw Error('invalid direct cubic');
   if(f.excluded){if(m!==null)throw Error('overlapping finite sweeps');excluded.add(id);cubic++;continue}
   if(!m||m.uncovered_triangles!==f.uncovered_triangles)throw Error('missing degree-three input');
   if(m.certificate){
    const w=m.certificate.coefficients,needed=dot(w,[729,7776,40176,133920])-27*m.uncovered_triangles*Math.max(0,w[3]);
    const maximum=m.multiplicity_caps_from_8.reduce((u,x,i)=>u+x*Math.max(0,dot(w,binom(i+8))),0);
    if(needed!==m.certificate.needed||maximum!==m.certificate.possible||needed<=maximum)throw Error('scalar certificate');
    excluded.add(id);degree3++;
   }
  }
  if(labelled!==rec[s].labelled_packings)throw Error('wrong labelled coverage');
 }
 const mask=b=>b.reduce((m,x)=>m|(1<<x),0);
 const canonical=b=>b.map(mask).sort((x,y)=>(x>>>0)-(y>>>0)).join(',');
 const lastId=last.group+'-'+last.action_class;
 if(canonical(blocks.get(lastId))!==canonical(last.blocks)||last.maximum_cubic!==568||last.forced_cubic!==1728)throw Error('wrong final design');
 // check-last-regular-class.mjs independently verifies the complete incidence proof for this seed.
 for(const r of maps){
  const m=r.point_map;
  if(m.length!==32||new Set(m).size!==32||m.some(x=>x<0||x>=32||!Number.isInteger(x)))throw Error('invalid bijection');
  if(canonical(blocks.get(r.source).map(b=>b.map(x=>m[x])))!==canonical(blocks.get(r.target)))throw Error('incorrect map '+r.source);
 }
 function propagate(){
  let done=false;while(!done){done=true;for(const {source,target} of maps){
    if(excluded.has(source)&&!excluded.has(target)){excluded.add(target);done=false}
    if(excluded.has(target)&&!excluded.has(source)){excluded.add(source);done=false}
  }}
 }
 propagate();
 const lastBatch=[...weight.keys()].filter(id=>!excluded.has(id));
 if(lastBatch.length!==6||lastBatch.reduce((n,id)=>n+weight.get(id),0)!==320)throw Error('unexpected last stratum');
 excluded.add(lastId);propagate();
 const unsolved=[...weight.keys()].filter(id=>!excluded.has(id));
 if(unsolved.length)throw Error('unproved action classes '+unsolved.join(','));
 return {groups:actual.length,groups_without_abstract_packings:actual.length-rec.length,classes:weight.size,labelled:[...weight.values()].reduce((a,b)=>a+b,0),cubic,additional_bounded_moments:degree3,point_permutations:maps.length,last_incidence_type:lastId,last_classes:lastBatch,remaining_action_classes:0};
}

import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const out=verifyClassification(read('./group-census.json').groups,read('./nonabelian-representatives.json'),read('./nonabelian-packing-counts.json'),read('./whole-block-cubic.json'),read('./whole-block-degree-three.json'),read('./incidence-transfers.json'),read('./last-regular-class.json'),read('../../cyclic-all/regular-cyclic-32-certificates.json'),read('../../binary-five/binary-partial-spreads.json'),read('../../abelian-five/representative-blocks.json'));
console.log(JSON.stringify(out,null,2));
