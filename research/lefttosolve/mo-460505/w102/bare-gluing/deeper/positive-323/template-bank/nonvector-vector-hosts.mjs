import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {appendFileSync,readFileSync,writeFileSync,renameSync} from 'node:fs';
import {deflateSync} from 'node:zlib';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';

const [kernel,corpusPath,translatedPath,forbiddenPath,negativePath,fragmentsPath,earlyPath,forcedPath,laterPath,output,witnessOutput,nativeOutput]=process.argv.slice(2);
const read=p=>JSON.parse(readFileSync(p)),hash=b=>createHash('sha256').update(b).digest('hex');
const {makeVectorAlgebra,defectsOfSample}=await import(pathToFileURL(resolve(kernel)).href);
const {V,rep,neg,plus,sub}=makeVectorAlgebra();
const plusV=(x,y)=>plus[x*V+y],minusV=(x,y)=>sub[x*V+y];
const line=(x,y)=>[rep[x],rep[y],rep[plusV(x,y)],rep[minusV(x,y)]].sort((a,b)=>a-b);
const key=L=>L[0]*V+L[1];
const F=read(fragmentsPath),corpus=read(corpusPath),translated=read(translatedPath),additional=read(forbiddenPath),negative=read(negativePath);
assert.equal(hash(JSON.stringify(F)),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
assert.equal(F.length,3481);
const base=new Map(defectsOfSample(corpus.sample_record)),bare=new Int16Array(V).fill(-1);
for(const [d,t]of base)bare[d]=t;
const extra=additional.records.map(row=>row.direction).sort((a,b)=>a-b);
assert.deepEqual(extra,[123,409,1123]);
const nonshort=new Set([...corpus.excluded_short_directions,...translated.additional_forbidden_shorts,1446,...extra]);
assert.equal(nonshort.size,129);
const ban=new Set(negative.facts.flatMap(f=>f.required_signed_differences.map(d=>d*V+f.possible_line_sum)));
const deny=(d,t)=>(t===0&&nonshort.has(d))||ban.has(d*V+t)||ban.has(neg[d]*V+t);
const requirements=new Map();let physicalTriples=0,nontrivialFacts=0;
for(const [i,[seed,points]] of F.entries()){
  for(let k=2;k<points.length;k++)for(let j=1;j<k;j++)for(let l=0;l<j;l++){
    const x=points[l],y=points[j],z=points[k],a=rep[minusV(y,x)],b=rep[minusV(z,x)],c=rep[minusV(z,y)];
    const U=a===b?-a:key(line(a,b)),s=plusV(x,plusV(y,z));
    if(!requirements.has(U))requirements.set(U,new Map());
    const group=requirements.get(U);
    for(const d of new Set([a,b,c])){
      const sk=d*V+s;
      if(!group.has(sk)){group.set(sk,[i,l,j,k]);nontrivialFacts++;}
    }
    physicalTriples++;
  }
}
const reqOutside=[],unconditional=new Map();
for(const [U,group]of requirements){
  const facts=[];
  for(const [sk,proof]of group){facts.push([Math.floor(sk/V),sk%V]);reqOutside.push([U,Math.floor(sk/V),sk%V,...proof]);}
  unconditional.set(U,facts);
}
const supports=new Map(),owners=new Int16Array(V).fill(-1);
for(const [d,t]of base)if(t&&!supports.has(key(line(d,t))))supports.set(key(line(d,t)),{L:line(d,t),t,d:rep[d]});
const olds=[...supports.values()];assert.equal(olds.length,36);
olds.forEach(({L},i)=>L.forEach(u=>{assert.equal(owners[u],-1);owners[u]=i}));
const dirs=Array.from({length:V-1},(_,i)=>i+1).filter(d=>rep[d]===d);
const partial=read(earlyPath).interval_files.flatMap(r=>r.rows.map(s=>s.sum));
const complete=new Set([...read(forcedPath).excluded_labels,...read(laterPath).all_host_signs_subsequently_excluded]);
const scope=[...olds.map(({d,t,L})=>({type:'original',d,t,L})),...partial.filter(t=>!complete.has(t)).map(t=>({type:'sum',d:1446,t,L:line(1446,t)}))];
assert.equal(scope.length,36+235);
const results={};const candidates={};
writeFileSync(nativeOutput+'.tmp','');
const HCache=new Map();
function fixedRequirements(dirH){
  const keys=new Set(dirH.map(d=>-d));
  for(const [j,u]of dirH.entries())for(let i=0;i<j;i++)keys.add(key(line(u,dirH[i])));
  assert.equal(keys.size,26);
  const need=new Map();
  for(const k of keys)for(const [d,s]of unconditional.get(k)??[]){
    if(need.has(d)&&need.get(d).s!==s)return {impossible:[need.get(d).k,k,d,need.get(d).s,s]};
    need.set(d,{s,k});
  }
  return {need};
}
for(const {type,d,t,L:G}of scope){
  if(type==='sum'&&process.env.W102_NATIVE_ONLY==='1')continue;
  const tag=type+'-'+d+'-'+t,h=rep[t],arms=G.filter(x=>x!==h),D=bare.slice();
  for(const p of arms)for(const x of [p,neg[p]]){assert(D[x]===-1||D[x]===t);D[x]=t;}
  const reached=new Set(G),elected=[],rejects=[],positive=[],headline={};
  let basicOrientations=0,allOrientations=0,priorSigned=0;
  const inc=k=>headline[k]=(headline[k]||0)+1;
  for(const b of dirs){
    if(reached.has(b))continue;
    const H=new Set([b,...G]);for(const g of G)for(const u of line(g,b))H.add(u);
    assert.equal(H.size,13);for(const u of H)reached.add(u);
    const dirH=[...H].sort((a,b)=>a-b);
    if(dirH.some(u=>owners[u]>=0&&!olds[owners[u]].L.every(y=>H.has(y)))){inc('crosses_existing_long_support');continue;}
    let handle=dirH.join(',');
    if(!HCache.has(handle))HCache.set(handle,fixedRequirements(dirH));
    const info=HCache.get(handle);
    if(info.impossible){inc('incompatible_required_line_sums');rejects.push([b,'two sums',...info.impossible]);continue;}
    const cmp=[...info.need].find(([u,{s}])=>(D[u]>=0&&D[u]!==s)||deny(u,s));
    if(cmp){inc('violates_forced_or_excluded_defect');rejects.push([b,'prior',cmp[0],cmp[1].s,cmp[1].k]);continue;}
    let compatible=0,firstLocal=null;
    for(const a of dirH.filter(x=>!G.includes(x)))for(const v of arms){
      const A=line(a,h).filter(x=>x!==a),B=line(a,v).filter(x=>x!==v);
      const short=dirH.filter(x=>!arms.includes(x)&&!A.includes(x)&&!B.includes(x));
      assert.equal(short.length,4);
      if(short.some(u=>D[u]>0||deny(u,0)))continue;
      for(const sa of [0,1])for(const sv of [0,1]){
        const s=sa?neg[a]:a,w=sv?neg[v]:v;
        if(A.some(x=>(D[x]>=0&&D[x]!==s)||deny(x,s))||B.some(x=>(D[x]>=0&&D[x]!==w)||deny(x,w)))continue;
        basicOrientations++;
        const incompatible=[...info.need].find(([u,{s:old}])=>old!==(A.includes(u)?s:B.includes(u)?w:short.includes(u)?0:t));
        if(incompatible){if(!firstLocal)firstLocal=[incompatible[0],incompatible[1].s,incompatible[1].k];continue;}
        compatible++;allOrientations++;positive.push([v,a,sa,sv]);
      }
    }
    if(compatible){elected.push([b,compatible]);inc('contains_compatible_signed_hosts');}
    else {inc('no_compatible_signed_host');rejects.push([b,'orbits',firstLocal]);}
  }
  assert.equal(reached.size,1093);assert.equal(Object.values(headline).reduce((a,b)=>a+b,0),121);
  results[tag]={type,d,t,G,projective_hosts:headline,compatible_vector_spaces:elected,signed_hosts:allOrientations,sampled_exclusion_reasons:rejects};
  if(type==='sum'&&(!candidates.minimum||allOrientations<candidates.minimum.signed_hosts))candidates.minimum={tag,signed_hosts:allOrientations,positive};
  if(type==='sum'&&!G.some(u=>owners[u]>=0)&&(!candidates.minimum_disjoint||allOrientations<candidates.minimum_disjoint.signed_hosts))candidates.minimum_disjoint={tag,signed_hosts:allOrientations,positive};
  if(type==='original'&&(!candidates.minimum_original||allOrientations<candidates.minimum_original.signed_hosts))candidates.minimum_original={tag,signed_hosts:allOrientations,positive};
  if(type==='sum'&&t===410)candidates.sum_410={tag,signed_hosts:allOrientations,positive};
  if(type==='original')appendFileSync(nativeOutput+'.tmp',JSON.stringify([tag,positive])+'\n');
}
const summary={};for(const typ of ['original','sum']){const r=Object.values(results).filter(x=>x.type===typ);summary[typ]={supports:r.length,wholly_excluded:r.filter(x=>!x.signed_hosts).map(x=>[x.d,x.t]),remaining_signs:r.reduce((n,x)=>n+x.signed_hosts,0),histogram_by_vector_host_class:{}};for(const row of r)for(const [k,n] of Object.entries(row.projective_hosts))summary[typ].histogram_by_vector_host_class[k]=(summary[typ].histogram_by_vector_host_class[k]||0)+n;}
const sourceHashes=Object.fromEntries([kernel,corpusPath,translatedPath,forbiddenPath,negativePath,fragmentsPath,earlyPath,forcedPath,laterPath].map(p=>[p.split('/').at(-1),hash(readFileSync(p))]));
const data=Buffer.from(JSON.stringify(reqOutside)),core={sample:323,fragment_commit:'27d71686a8c7c40ce77423c6799938c838ef7419',negative_pair_commit:'d0761f01754a7308faccfd97001b6ef445fc64ac',forbidden_short_direction_count:nonshort.size,source_sha256:sourceHashes,physical_certificate_rows:F.length,physical_triples:physicalTriples,distinct_signed_requirements:reqOutside.length,summary,results,candidates,ambient_completion_proved:false};
writeFileSync(output,JSON.stringify(core)+'\n');writeFileSync(witnessOutput,JSON.stringify({encoding:'zlib+base64',format:'[span key, projective difference, required sum, fragment index, three point indexes]',rows:reqOutside.length,sha256:hash(data),data:deflateSync(data,{level:9}).toString('base64')})+'\n');
renameSync(nativeOutput+'.tmp',nativeOutput);
console.log('host summaries',JSON.stringify(summary));
