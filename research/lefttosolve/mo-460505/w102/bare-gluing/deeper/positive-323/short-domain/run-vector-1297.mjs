import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync, writeFileSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {inflateSync} from 'node:zlib';

import {indexFragmentPairs, vectorCosetFilter} from './vector-coset-equivalences.mjs';

const dir=dirname(fileURLToPath(import.meta.url));
const read=name=>JSON.parse(readFileSync(join(dir,name)));
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');
// The pinned upstream generator also has a positional command-line entry point.
// Consume our own arguments before importing it.
const [maskPath,groupsPath,outputPath,firstSpace,lastSpace]=process.argv.splice(2);
const {allTemplateTables,throughDirectionGeometry}=await import('../nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs');
if (!outputPath) throw Error('Usage: node run-vector-1297.mjs signed-mask.bin canonical-groups.bin result.json [first-space last-space]');
const mask=readFileSync(maskPath), groupBytes=readFileSync(groupsPath);
assert.equal(sha(mask),'41d834005d66466e7da9747b7486c3fb0ba11c79da158b101aa3155c423ce25c');
assert.equal(sha(groupBytes),'af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc');
const labels=new Uint32Array(groupBytes.buffer,groupBytes.byteOffset,groupBytes.length/4);
assert.equal(labels.length,3481*2187);
assert.equal(new Uint8Array(Uint32Array.of(1).buffer)[0],1,'This runner expects little-endian typed arrays.');
const fragmentDoc=read('nonvector-fragments.json');
const fragmentBytes=inflateSync(Buffer.from(fragmentDoc.data,'base64'));
assert.equal(sha(fragmentBytes),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
const fragments=JSON.parse(fragmentBytes);
const spec={catalogue:read('direct-census.json').sample_record};
const G=throughDirectionGeometry(spec,fragments);
const {n,add,sub,neg,rep,localDirs,localLines}=G, d=1297;
// A vector with nonzero least trit complements the six-dimensional low-trit-zero subspace.
assert.notEqual(d%3,0);
assert.equal(G.spaces.length,11011);
const f2=allTemplateTables();
assert.equal(f2.balanced.length,3744);
const pairs=indexFragmentPairs(G,fragments);
const forbidden=(a,t)=>{const k=a*n+t;return Boolean(mask[k>>3]&(1<<(k&7)));};
const ns=new Set(read('nonvector-forbidden-sums.json').nonshort_inputs_including_native_arms);
for (const a of [443,326,1058,484,52]) ns.add(a);
for (const [a,t] of G.initial) if(t){ns.add(a);ns.add(rep[t]);}
for (let a=1;a<n;a++) if(rep[a]===a&&forbidden(a,0)) ns.add(a);
assert(ns.has(d));
const eligible=new Set();
for (let t=1;t<n;t++){
  const a=[d,rep[add(d,t)],rep[sub(t,d)]];
  if (new Set(a).size===3&&!a.includes(0)&&G.initial.get(rep[t])!==0&&
      a.every(q=>!forbidden(q,t)&&(!G.initial.has(q)||G.initial.get(q)===t))) eligible.add(t);
}
const coarse=Array(n).fill(0), final=Array(n).fill(0), witnesses={}, hostCounts=[],stats={};
function count(k){stats[k]=(stats[k]||0)+1;}
const first=Number(firstSpace??0), last=Number(lastSpace??G.spaces.length);
assert(Number.isInteger(first)&&Number.isInteger(last)&&first>=0&&first<last&&last<=G.spaces.length);
for (let h=first;h<last;h++){
  const basis=[d,...G.spaces[h]], points=Array(27), local=new Map();
  for (let i=0;i<27;i++){
    let q=i,z=0;
    for(const b of basis){const a=q%3;q=Math.floor(q/3);if(a)z=add(z,a===1?b:neg[b]);}
    points[i]=z;local.set(z,i);
  }
  assert.equal(local.size,27);
  const axes=localDirs.map(i=>rep[points[i]]), inside=new Set(axes);
  if (G.nativeSupports.some(L=>L.some(x=>inside.has(x))&&!L.every(x=>inside.has(x)))) {
    count('native_support');continue;
  }
  const req=Array(13).fill(-1);let conflict=false;
  function requireValue(a,t) {
    const j=axes.indexOf(a);
    assert(j>=0);
    if (!local.has(t)||(req[j]>=0&&req[j]!==t)){conflict=true;return;}
    req[j]=t;
  }
  for(const a of axes){
    if(G.initial.has(a))requireValue(a,G.initial.get(a));
    if(G.one.has(a))requireValue(a,G.one.get(a));
  }
  for(const L of localLines){
    const obligations=G.two.get(G.lineId(points[L[0]],points[L[1]]));
    if(obligations)for(const [a,t]of obligations)requireValue(a,t);
  }
  if(conflict){count('fragment_intersection');continue;}
  const allow=axes.map((a,i)=>points.map(t=>
    (req[i]<0||req[i]===t)&&(i!==0||eligible.has(t))&&(t!==0||!ns.has(a))&&!forbidden(a,t)));
  const order=axes.map((_,i)=>i).sort((a,b)=>allow[a].filter(Boolean).length-allow[b].filter(Boolean).length);
  if(!allow[order[0]].some(Boolean)){count('empty_axis');continue;}
  const check=vectorCosetFilter(G,basis,pairs,labels);
  let before=0,after=0;
  for(let k=0;k<f2.balanced.length;k++){
    const T=f2.balanced[k];
    if(!T[0]||order.some(a=>!allow[a][T[a]]))continue;
    const t=points[T[0]];coarse[t]++;before++;
    if(!check.accepts(T))continue;
    final[t]++;after++;
    if(!witnesses[t])witnesses[t]=[h,k];
  }
  if(before)hostCounts.push([h,before,after]);
  count(!before?'no_balanced_table':!after?'incompatible_equivalent_incidences':'locally_feasible');
}
const permitted=[...eligible];
const result={sample:323,direction:d,signed_mask_sha256:sha(mask),canonical_groups_sha256:sha(groupBytes),
  spaces:G.spaces.length,templates:f2.balanced.length,initial_options:permitted,
  options_excluded:first===0&&last===G.spaces.length?permitted.filter(t=>!final[t]):null,
  additional_class_exclusions:first===0&&last===G.spaces.length?permitted.filter(t=>coarse[t]&&!final[t]):null,
  examined_range:[first,last],
  before_count_by_sum:coarse,after_count_by_sum:final,first_local_examples:witnesses,
  before_and_after_by_basis:hostCounts,space_outcomes:stats,ambient_completion_proved:false};
writeFileSync(outputPath,JSON.stringify(result)+'\n');
console.log('D1297',permitted.length,'initial signed totals;',result.options_excluded?.length??'pending','excluded;',
  final.filter(Boolean).length,'locally feasible;',final.reduce((a,b)=>a+b,0),'signed local models.');
