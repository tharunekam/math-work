// Enumerate compulsory vector planes containing the signed line D(271)=850.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {deflateSync, inflateSync} from 'node:zlib';

const here=dirname(fileURLToPath(import.meta.url));
const [groupsArg,outputArg,dataArg,geomArg,maskArg,cosetArg,physicalArg,conditionalGroupDir]=process.argv.splice(2);
if(!outputArg)throw Error('node census-signed850-hosts.mjs labels.bin output.json [short-domain-dir] [geometry-module] [full-mask-dir] [coset-module] [physical-flag-dir] [conditional-group-dir]');
const data=dataArg||here, maskDir=maskArg||data;
const generator=geomArg||join(data,'../nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs');
const {allTemplateTables, throughDirectionGeometry}=await import(pathToFileURL(resolve(generator)));
const {indexFragmentPairs, vectorCosetFilter}=await import(pathToFileURL(resolve(cosetArg||join(data,'vector-coset-equivalences.mjs'))));
const read=(name,dir=data)=>JSON.parse(readFileSync(join(dir,name)));
const digest=b=>createHash('sha256').update(b).digest('hex');
const decode=o=>{
  const bytes=inflateSync(Buffer.from(o.bitmask_zlib_base64, 'base64'));
  assert.equal(bytes.length,597872);
  assert.equal(digest(bytes),o.bitmask_sha256);
  return bytes;
};
const signedSamples=read('vector-1297-rare-models.json').filter(m=>m.t===1834);
assert.deepEqual(signedSamples.map(m=>m.template).sort(),[1857,1861]);
const frag=read('nonvector-fragments.json');
const src=inflateSync(Buffer.from(frag.data,'base64'));
assert.equal(digest(src),'ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad');
const fragments=JSON.parse(src);
const G=throughDirectionGeometry({catalogue:read('direct-census.json').sample_record},fragments);
const {n,add,neg,rep,sub,localDirs,localLines,initial}=G;
const templateFile=process.env.W102_CANONICAL_TEMPLATE_BANK;
let templateBank;
if(templateFile){
  const raw=readFileSync(templateFile);
  assert.equal(raw.length,48672);
  templateBank={balanced:Array.from({length:3744},(_,k)=>Array.from(raw.subarray(13*k,13*k+13)))};
} else {
  templateBank=allTemplateTables();
}
assert.equal(templateBank.balanced.length,3744);
assert.equal(digest(Uint8Array.from(templateBank.balanced.flat())),'e3b6ca70448aef7be26237a011914ba08834230fbc91d1d00d3765dc2b24cee4');
const commonNeg=decode(read('absolute-signed-623903.json'));
const oldCommon=decode(read('vector-1297-1834-shared-pencil-mask.json'));
const rule1=read('signed1834-forces-short1322.json');
const rule2=read('signed1834-second-pencil-feedback.json');
const rule3=read('signed1834-third-pencil-feedback.json');
const deltas=[rule1,rule2.incremental_after_prior_2595_cells,rule3.direct_850_complement_above_44,rule3.pencil_45_fresh_beyond_direct].map(decode);
const stages=[commonNeg,oldCommon,...deltas];
const groupBytes=readFileSync(groupsArg);assert.equal(digest(groupBytes),'00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981');
assert.equal(new Uint8Array(Uint32Array.of(1).buffer)[0],1);
const labels=new Uint32Array(groupBytes.buffer,groupBytes.byteOffset,groupBytes.length/4);
const pairs=indexFragmentPairs(G,fragments);
const ns=new Set(read('nonvector-forbidden-sums.json').nonshort_inputs_including_native_arms);
for(const [a,t]of initial)if(t){ns.add(a);ns.add(rep[t]);}
const has=(m,d,t)=>Boolean(m[(n*d+t)>>3] & 1<<((n*d+t)%8));
const dirsS=[271,1121,1308];
function embed(basis) {
  const points=Array.from({length:27},(_,i)=>{
    let p=0;
    for(const b of basis){let j=i%3;i=Math.floor(i/3);if(j)p=add(p,j===1?b:neg[b]);}
    return p;
  });
  assert.equal(new Set(points).size,27);
  return points;
}
// A three-space over the compulsory two-space has exactly 18 exterior vectors.
// The first uncovered vector yields a unique canonical extension.
const U=new Set();for(const a of [0,271,neg[271]])for(const b of [0,850,neg[850]])U.add(add(a,b));
assert.equal(U.size,9);const seen=new Set(U),spaces=[];
for(let w=1;w<n;w++)if(!seen.has(w)){
  const basis=[271,850,w],pts=embed(basis);
  for(const x of pts)if(!U.has(x)){assert(!seen.has(x));seen.add(x);}
  spaces.push({basis,pts,axes:localDirs.map(z=>rep[pts[z]])});
}
assert.equal(spaces.length,121);assert.equal(seen.size,2187);
const compatibleTemplates=templateBank.balanced.map((T,k)=>({T,k})).filter(({T})=>T[0]===3);
for(const {T}of compatibleTemplates)for(const d of [1,4,5])assert.equal(T[localDirs.indexOf(d)],3);
const result={specimen:323,condition:[1297,1834],forced_line:{axes:dirsS,sum:850},stage45_mask_pin:'53d51052e89490aabb2918258417a54f1c5aa195',absolute_sha256:digest(commonNeg),common_delta_sha256:deltas.map(digest),canonical_label_sha256:digest(groupBytes),source_fragment_sha256:digest(src),dimension_three_hosts:spaces.length,all_balanced_templates:templateBank.balanced.length,templates_matching_forced_line:compatibleTemplates.length,physical_rows:physicalArg?'included':'not supplied',conditional_groups:conditionalGroupDir?'included':'not supplied',models:[]};
const projectedModels=[];
for(const prior of signedSamples){
  const m=prior.template,fullMeta=read('signed1834-'+m+'-full-45-mask.json',maskDir);
  const full=decode(fullMeta);
  const fixed=new Map(initial);
  for(const [a,z]of [...prior.table,[1322,0],...dirsS.map(a=>[a,850])]){
    assert(!fixed.has(a)||fixed.get(a)===z);fixed.set(a,z);
  }
  const existing=new Set(prior.table.map(r=>r[0]));
  const fixedShort=[...fixed].filter(([,s])=>s===0).map(([a])=>a);
  const forbiddenCaps=new Set(ns);
  function capOK(extra){
    const short=[...new Set([...fixedShort,...extra])],selected=new Set(short);
    for(let i=0;i<short.length;i++)for(let j=0;j<i;j++){
      if(selected.has(rep[add(short[i],short[j])])||selected.has(rep[sub(short[i],short[j])]))return false;
    }
    return true;
  }
  assert(capOK([]));
  let flags=null,conditionalPos=null;
  if(physicalArg){
    flags=readFileSync(join(physicalArg,'signed1834-'+m+'-45-flags.bin'));
    assert.equal(digest(flags),new Map(rule3.models).get(m).flags);
    conditionalPos=Array.from({length:fragments.length},(_,f)=>{
      const row=[];for(let p=0;p<n;p++)if(flags[f*n+p]===1)row.push(p);return [f,row];
    });
  }
  let conditionGroups=null,conditionGroupsDigest=null;
  if(conditionalGroupDir){
    assert(physicalArg,'Conditional groups also require their physical flags');
    const bytes=readFileSync(join(conditionalGroupDir,'groups45-'+m+'.bin'));
    assert.equal(bytes.length,3481*n*4);
    conditionGroupsDigest=digest(bytes);
    assert.equal(conditionGroupsDigest,m===1857?'18d5f8ea38f559b9628ea5f43aeaaecfd1aac9f8788a0252ad7116ba7d10d747':'4254bd15b55162d0898bee7dab2646de3c077766d29c9a08b8e7d71ff86ec569');
    conditionGroups=new Uint32Array(bytes.buffer,bytes.byteOffset,bytes.length/4);
  }
  const extraPairs=conditionalPos?indexFragmentPairs(G,conditionalPos):null;
  const checkpoints={};
  const keep=(label,h,count)=>{const st=checkpoints[label]??={spaces:0,signed:0};st.spaces++;st.signed+=count;};
  const survivors=[];
  for(const {basis,pts,axes}of spaces){
    const ax=new Set(axes);const inOld=axes.filter(d=>existing.has(d));
    let alive=compatibleTemplates;
    keep('on_forced_line',basis,alive.length);
    if(inOld.length>=2&&inOld.length!==13)continue;
    keep('existing_vector_intersection_dimension',basis,alive.length);
    if(G.nativeSupports.some(L=>L.some(d=>ax.has(d))&&!L.every(d=>ax.has(d))))continue;
    keep('original_compulsory_nonshort_supports',basis,alive.length);
    const obligations=new Map();
    if(axes.some(a=>fixed.has(a)&&!pts.includes(fixed.get(a))))continue;
    for(const a of axes)if(fixed.has(a))obligations.set(a,fixed.get(a));
    alive=alive.filter(({T})=>axes.every((a,i)=>!obligations.has(a)||pts[T[i]]===obligations.get(a)));
    if(!alive.length)continue;keep('all_assigned_cells',basis,alive.length);
    alive=alive.filter(({T})=>capOK(axes.filter((a,i)=>T[i]===0))&&axes.every((a,i)=>T[i]!==0||!forbiddenCaps.has(a)));
    if(!alive.length)continue;keep('projective_short_cap',basis,alive.length);
    const filters=[...stages,full];
    const names=['absolute_623903','common_previous','short_1322','44_pencil','forced_850_complement','45_pencil','per_template_full'];
    for(let j=0;j<filters.length;j++){
      const mask=filters[j];alive=alive.filter(({T})=>axes.every((a,i)=>!has(mask,a,pts[T[i]])));
      if(alive.length)keep(names[j],basis,alive.length);else break;
    }
    if(!alive.length)continue;
    let impossible=false;const req=new Map();
    function demand(d,s){if(s<0||!pts.includes(s)||req.has(d)&&req.get(d)!==s)impossible=true;else req.set(d,s);}
    for(const a of axes)if(G.one.has(a))demand(a,G.one.get(a));
    for(const line of localLines){
      const table=G.two.get(G.lineId(pts[line[0]],pts[line[1]]));
      if(table)for(const [d,s]of table)demand(d,s);
    }
    if(impossible)continue;
    alive=alive.filter(({T})=>axes.every((a,i)=>!req.has(a)||req.get(a)===pts[T[i]]));
    if(!alive.length)continue;keep('nonvector_fragment_intersections',basis,alive.length);
    const eq=vectorCosetFilter(G,basis,pairs,labels);
    alive=alive.filter(({T})=>eq.accepts(T));
    if(!alive.length)continue;keep('bare_equal_incidence_classes',basis,alive.length);
    if(flags){
      const allow=axes.map(a=>pts.map(t=>{
        for(const [f,x,y,sum]of extraPairs[a]){
          const z=sub(t,sum);
          if(flags[n*f+z]===2)return false;
        }
        return true;
      }));
      // Three known interior points in a translate of H must be a geometric line.
      // Impose such triples by starting from its pair and trying each local sum.
      const cosets=new Int16Array(n).fill(-1);let tag=0;
      for(let i=0;i<n;i++)if(cosets[i]<0){for(const u of pts)cosets[add(i,u)]=tag;tag++;}
      assert.equal(tag,81);const demandTriple=new Map();let four=false;
      for(const [f,X]of conditionalPos){
        const buckets=new Map();
        for(const p of X){const id=cosets[p];let bucket=buckets.get(id);if(!bucket)buckets.set(id,bucket=[]);bucket.push(p);}
        for(const z of buckets.values()){
          if(z.length>=4){four=true;break;}
          if(z.length===3){const [x,y,p]=z,s=add(add(x,y),p);
            for(const d of [rep[sub(x,y)],rep[sub(x,p)],rep[sub(y,p)]]){if(demandTriple.has(d)&&demandTriple.get(d)!==s){four=true;break;}demandTriple.set(d,s);}
          }
        }
        if(four)break;
      }
      if(four)continue;
      alive=alive.filter(({T})=>axes.every((a,i)=>allow[i][T[i]]&&(!demandTriple.has(a)||demandTriple.get(a)===pts[T[i]])));
      if(!alive.length)continue;keep('conditioned_physical_flags',basis,alive.length);
    }
    if(conditionGroups) {
      const eq45=vectorCosetFilter(G,basis,extraPairs,conditionGroups);
      alive=alive.filter(({T})=>eq45.accepts(T));
      if(!alive.length)continue;keep('conditioned_pencil_equalities',basis,alive.length);
    }
    if(alive.length)survivors.push({basis,templates:alive.map(q=>q.k)});
  }
  const holeProjection=new Map(),allPhysical=[];
  for(const row of survivors){
    const pts=embed(row.basis),axes=localDirs.map(i=>rep[pts[i]]),hole=axes.indexOf(850);
    assert(hole>=0);
    for(const k of row.templates){
      const T=templateBank.balanced[k],cells=axes.map((a,j)=>[a,pts[T[j]]]);
      const t=pts[T[hole]];holeProjection.set(t,(holeProjection.get(t)||0)+1);allPhysical.push(new Map(cells));
    }
  }
  const forcedCells=allPhysical.length?[...allPhysical[0]].filter(([d,t])=>allPhysical.every(table=>table.get(d)===t)).sort((x,y)=>x[0]-y[0]):[];
  projectedModels.push({model:m,full,fixed,possible:new Set(allPhysical.flatMap(M=>[...M].filter(([,t])=>t>0).map(([d,t])=>n*d+t))),holeProjection});
  result.models.push({template:m,conditional_groups_sha256:conditionGroupsDigest,forced_cells:forcedCells,hole_850_options:[...holeProjection].sort((x,y)=>x[0]-y[0]),existing_basis:prior.basis,mask_sha256:digest(full),conditional_flags_sha256:flags?digest(flags):null,checkpoints,survivors,remaining_spaces:survivors.length,remaining_tables:survivors.reduce((s,o)=>s+o.templates.length,0)});
}
// A long orbit whose 2-space meets U has a known nonshort axis (possibly its hole)
// in common with U. Its unique vector plane must then be the compulsory host.
const uDirs=[271,850,1121,1308];
const closureLines=new Map();
for(const q of uDirs)for(let a=1;a<n;a++)if(a===rep[a] && a!==q){
  const L=[q,a,rep[add(q,a)],rep[sub(q,a)]].sort((x,y)=>x-y);
  closureLines.set(L.join('.'),L);
}
assert.equal(closureLines.size,1453);
const sharedDelta=Buffer.alloc(commonNeg.length),individual=projectedModels.map(()=>Buffer.alloc(commonNeg.length));
const counts=projectedModels.map(()=>({eligible:0,represented:0,removed:0}));
const byLineRole={hole_in_U:0,arm_in_U:0,span_U:0};
let previouslyEligible=0, commonRemoved=0;
const set=(mask,d,s)=>{const i=d*n+s;mask[i>>3]|=1<<(i%8);};
for(const L of closureLines.values())for(const hole of L)for(const t of [hole,neg[hole]]){
  const arms=L.filter(d=>d!==hole);assert.equal(arms.length,3);
  let eligible=false,possible=false;
  for(const [j,M] of projectedModels.entries()){
    const can=M.possible.has(n*arms[0]+t);
    assert(arms.every(a=>M.possible.has(n*a+t)===can));
    const passes=M.fixed.get(hole)!==0&&arms.every(a=>(!M.fixed.has(a)||M.fixed.get(a)===t)&&!has(M.full,a,t));
    if(can)assert(passes,'a represented long orbit cannot fail the earlier constraints');
    if(!passes)continue;
    eligible=true;counts[j].eligible++;
    if(can){counts[j].represented++;possible=true;}
    else{counts[j].removed++;for(const a of arms)set(individual[j],a,t);}
  }
  if(eligible)previouslyEligible++;
  if(eligible&&!possible){
    commonRemoved++;for(const a of arms)set(sharedDelta,a,t);
    byLineRole[L.every(a=>uDirs.includes(a))?'span_U':uDirs.includes(hole)?'hole_in_U':'arm_in_U']++;
  }
}
function packed(raw){
  let bits=0;for(let b of raw)while(b){bits++;b&=b-1;}
  return {cells:bits,bitmask_sha256:digest(raw),bitmask_zlib_base64:deflateSync(raw,{level:9}).toString('base64')};
}
const shared=packed(sharedDelta);assert.equal(shared.cells,3*commonRemoved);
const holes=new Set(projectedModels.flatMap(m=>[...m.holeProjection.keys()]));
result.nonnative_and_native_projection={basis_point_directions:uDirs,projective_lines_examined:closureLines.size,long_signed_orbits_examined:8*closureLines.size,previously_eligible_in_either_model:previouslyEligible,common_new_long_orbits:commonRemoved,role_counts:byLineRole,common_delta:shared,model_deltas:counts.map((count,j)=>({model:projectedModels[j].model,...count,delta:packed(individual[j])})),distinct_surviving_totals_D850:holes.size,totals_D850_selecting_sole_prior_template:projectedModels.map(M=>({model:M.model,totals:[...M.holeProjection.keys()].filter(t=>projectedModels.every(O=>O===M||!O.holeProjection.has(t))).sort((a,b)=>a-b)}))};
writeFileSync(outputArg,JSON.stringify(result)+'\n');
for(const o of result.models)console.log(JSON.stringify({model:o.template,checkpoints:o.checkpoints,remaining_spaces:o.remaining_spaces,remaining_tables:o.remaining_tables}));
