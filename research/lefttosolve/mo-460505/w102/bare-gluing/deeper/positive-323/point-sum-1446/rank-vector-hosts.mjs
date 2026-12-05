import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';

const [algebraFile,corpusFile,planesFile,nonvectorFile,regionFile,solvedFile,geometryFile,output,bestFile]=process.argv.slice(2);
const {makeVectorAlgebra,defectsOfSample}=await import(pathToFileURL(resolve(algebraFile)).href);
const rd=p=>JSON.parse(readFileSync(p));
const digest=p=>createHash('sha256').update(readFileSync(p)).digest('hex');
const {V,plus,sub,rep,neg}=makeVectorAlgebra();
const add=(x,y)=>plus[x*V+y], minus=(x,y)=>sub[x*V+y];
const line=(x,y)=>[rep[x],rep[y],rep[add(x,y)],rep[minus(x,y)]].sort((x,y)=>x-y);
const lineKey=(x,y)=>{const L=line(x,y);return L[0]*V+L[1]};
const corpus=rd(corpusFile), prior=rd(planesFile), nonvector=rd(nonvectorFile),region=rd(regionFile);
const forbidden=new Set([...corpus.excluded_short_directions,...prior.additional_forbidden_shorts,1446]);
assert.equal(forbidden.size,126);
const base=new Map(defectsOfSample(corpus.sample_record)),D=new Int16Array(V).fill(-1);
for(const [d,t]of base)D[d]=t;
const ban=new Set(nonvector.facts.flatMap(f=>f.required_signed_differences.map(d=>d*V+f.possible_line_sum)));
const stars=new Map(),owner=new Int16Array(V).fill(-1);
for(const [d,v] of base)if(v){const k=lineKey(d,v);if(!stars.has(k))stars.set(k,line(d,v));}
const supports=[...stars.values()];assert.equal(supports.length,36);
supports.forEach((L,i)=>L.forEach(d=>{assert.equal(owner[d],-1);owner[d]=i}));
const eliminated=new Set([...rd(solvedFile).excluded_labels,...rd(geometryFile).all_host_signs_subsequently_excluded]);
const initial=region.interval_files.flatMap(r=>r.rows.map(s=>s.sum)).filter(t=>!eliminated.has(t));
assert.equal(initial.length,235);
const dirs=Array.from({length:V-1},(_,i)=>i+1).filter(d=>d===rep[d]);
const evidence=nonvector.facts.map(f=>f.unconditionally_coplanar_points);
const rank=F=>{let span=new Set([0]);for(const p of F){const v=minus(p,F[0]);if(span.has(v))continue;span=new Set([...span].flatMap(x=>[x,add(x,v),minus(x,v)]));}return span.size};
evidence.forEach(F=>assert.equal(rank(F),729));
const choices={};let best=null;let bestDisjoint=null;
for(const t of initial){
  const h=rep[t],G=line(1446,t),arms=G.filter(x=>x!==h);
  for(const d of arms)for(const u of [d,neg[d]]){assert(D[u]===-1||D[u]===t);D[u]=t;}
  const isNonlinear=(x,y,z)=>{const T=add(x,add(y,z));return [minus(x,y),minus(x,z),minus(y,z)].some(d=>(D[d]>=0&&D[d]!==T)||(!T&&forbidden.has(rep[d]))||ban.has(d*V+T));};
  const denyLines=new Map(),denyPoints=new Map();
  for(const [i,F]of evidence.entries())for(let z=2;z<F.length;z++)for(let y=1;y<z;y++)for(let x=0;x<y;x++){
    if(!isNonlinear(F[x],F[y],F[z]))continue;
    const a=minus(F[y],F[x]),b=minus(F[z],F[x]),reason=[i,F[x],F[y],F[z]];
    if(rep[a]===rep[b])denyPoints.set(rep[a],reason);else denyLines.set(lineKey(a,b),reason);
  }
  const reached=new Set(G),viable=[],Hstats={crosses_required_support:0,crosses_nonvector_plane:0,locally_impossible:0,locally_admissible:0};
  const allSigns=[],fixedUpper=[];let numH=0,filteredByNew=0,filteredByShort=0,filteredByGlobal=0;
  for(const b of dirs){
    if(reached.has(b))continue;
    const H=new Set([b,...G]);for(const g of G)for(const u of line(g,b))H.add(u);
    assert.equal(H.size,13);for(const u of H)reached.add(u);numH++;
    let contained=true;
    for(const u of H){const o=owner[u];if(o>=0&&!supports[o].every(y=>H.has(y))){contained=false;break;}}
    if(!contained){Hstats.crosses_required_support++;continue;}
    const dirH=[...H].sort((p,q)=>p-q);
    const reject=dirH.some((p,i)=>denyPoints.has(p)||dirH.slice(0,i).some(q=>denyLines.has(lineKey(p,q))));
    if(reject){Hstats.crosses_nonvector_plane++;continue;}
    const pool=dirH.filter(x=>!G.includes(x));assert.equal(pool.length,9);
    let count=0;
    for(const a of pool)for(const v of arms){
      const A=line(a,h).filter(x=>x!==a),B=line(a,v).filter(x=>x!==v);
      const short=dirH.filter(x=>!G.includes(x)&&!A.includes(x)&&!B.includes(x)&&x!==a&&x!==v);
      // The three disjoint arms determine every local assignment; h lies on A and a lies on B.
      assert.equal(new Set([...A,...B,...arms]).size,9);assert.equal(short.length,4);
      if(short.some(x=>D[x]>0||forbidden.has(x))){filteredByShort+=4;continue;}
      for(const ia of [0,1])for(const iv of [0,1]){
        const sa=ia?neg[a]:a,sv=iv?neg[v]:v;
        if(A.some(x=>D[x]>=0&&D[x]!==sa)||B.some(x=>D[x]>=0&&D[x]!==sv)){filteredByGlobal++;continue;}
        if(A.some(x=>ban.has(x*V+sa)||ban.has(neg[x]*V+sa))||B.some(x=>ban.has(x*V+sv)||ban.has(neg[x]*V+sv))){filteredByNew++;continue;}
        count++;allSigns.push([v,a,ia,iv]);
      }
    }
    if(count){Hstats.locally_admissible++;viable.push([b,count]);}
    else Hstats.locally_impossible++;
    fixedUpper.push([b,count]);
  }
  assert.equal(numH,121);assert.equal(reached.size,1093);
  const row={sum:t,forced_support:G,host_census:Hstats,admissible_vector_hosts:viable,excluded_orientations_by_nonshort:filteredByShort,
    excluded_orientations_by_prescription:filteredByGlobal,excluded_orientations_by_new_nonvector_defect:filteredByNew,
    signed_host_upper_bound:allSigns.length};
  choices[t]=row;
  if(!best||row.signed_host_upper_bound<best.row.signed_host_upper_bound)best={row,signs:allSigns};
  if(!G.some(p=>owner[p]>=0)&&(!bestDisjoint||row.signed_host_upper_bound<bestDisjoint.row.signed_host_upper_bound))bestDisjoint={row,signs:allSigns};
  for(const d of arms)for(const u of [d,neg[d]])D[u]=base.get(u)??-1;
}
const hashes=Object.fromEntries([corpusFile,planesFile,nonvectorFile,regionFile,solvedFile,geometryFile].map(p=>[p.split('/').at(-1),digest(p)]));
const result={sample:323,direction:1446,source_sha256:hashes,certified_coplanar_fragment_commit:'d0761f01754a7308faccfd97001b6ef445fc64ac',checked_sums:initial.length,
  field_order:3,projective_points:1093,projective_planes_through_one_line:121,choices,ambient_completion_proved:false};
writeFileSync(output,JSON.stringify(result)+'\n');writeFileSync(bestFile,JSON.stringify({overall:best,disjoint:bestDisjoint})+'\n');
console.log('Unsigned domains',Object.values(choices).map(x=>[x.signed_host_upper_bound,x.sum]).sort((a,b)=>a[0]-b[0]).slice(0,20));
