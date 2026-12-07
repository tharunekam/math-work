/* Run from a W102 checkout. The input and output checkpoint are separate;
 * the hosted publisher compares the prior result's Git blob before pushing. */
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, writeFileSync, renameSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { codec, enumerate, geometry, loadInputs } from './enumerate-required-native.mjs';
import { makeEnvironment, ops, prepareRoot, sha, solveMarkedIntersection, verifyMarkedLeaf } from '../../../verify.mjs';

const here = new URL('./', import.meta.url);
const parent = new URL('../',here);
const lane = new URL('../../../',here);
const positive323 = new URL('../../../../../',lane);
const read = p => JSON.parse(readFileSync(p,'utf8'));
const textHash = x => createHash('sha256').update(x).digest('hex');
const [worldText, input, output, maxText, secondsText] = process.argv.slice(2);
const world = Number(worldText), maxUnits = Number(maxText), seconds = Number(secondsText);
assert.equal(world,172,'the hosted reservation covers original world 172 only');
assert.ok(maxUnits>=1 && maxUnits<=64 && Number.isInteger(maxUnits));
assert.ok(seconds>=5 && seconds<=900 && Number.isInteger(seconds));
assert.notEqual(input,output);
const planBytes=readFileSync(new URL('plan-455-next-native-supports.json',here));
assert.equal(textHash(planBytes),'3cd24e68af5a154384562e4d0cafe1818bc83b56114aa3c804206488a2f2c27b');
const plan=JSON.parse(planBytes);
assert.equal(plan.specimen,323);assert.deepEqual(plan.condition,[1297,33]);
const parents=plan.worlds[String(world)].slice().sort((a,b)=>
  a.planned_upper_ids.length-b.planned_upper_ids.length||a.keys[1].localeCompare(b.keys[1]));
assert.equal(parents.length,12);
const scope='specimen-323-D1297-33-fourth-world-172-v1';
const digest=textHash(planBytes);
const state=existsSync(input)?read(input):{scope,plan_sha256:digest,world,units:0,nodes:{},full_native_choices:[]};
assert.equal(state.scope,scope);assert.equal(state.plan_sha256,digest);assert.equal(state.world,world);
assert.ok(Number.isSafeInteger(state.units)&&state.units>=0);
const ancestorFile=new URL('plane-world-172.json',parent);
const predecessor=existsSync(ancestorFile)?read(ancestorFile):null;
if(predecessor){assert.equal(predecessor.world,172);assert.deepEqual(predecessor.condition,[1297,33]);}
const inputs=loadInputs(process.cwd()), frame=geometry(inputs,codec);
const temp=mkdtempSync(join(tmpdir(),'w102-172-'));
const originalData=process.env.W102_NATIVE_59984;
try {
  if(!originalData) {
    const project=new URL('template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/',positive323);
    const path=join(temp,'rows.bin');
    execFileSync('python3',[fileURLToPath(new URL('decode-native-59984.py',project)),
      fileURLToPath(new URL('native-59984-physical.json',project)),path]);
    process.env.W102_NATIVE_59984=path;
  }
  const {g,flags,negative}=prepareRoot([[7,1351]]);
  assert.equal(sha(flags),'794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954');
  const fromLane=p=>read(new URL(p,lane));
  for(const list of [fromLane('complete.json').signed_inference.representatives,
    fromLane('third/first-26-complete.json').additional_orbits,fromLane('third/signed-after-26-638208.json').further_absolute,
    fromLane('bare-forest/conditional-d33-18.json').consequences.map(r=>r.remaining),
    fromLane('bare-forest/conditional-native-binaries.json').new_orbits.map(r=>r.forbidden)]) {
    for(const [d,t] of list)for(const a of [d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]) {
      const k=a*g.N+t; negative[k>>3]|=1<<(k&7);
    }
  }
  assert.equal(sha(negative),'fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c');
  const begin=state.units, deadline=Date.now()+seconds*1000;
  const more=()=>state.units-begin<maxUnits && (state.units===begin||Date.now()<deadline);
  const queue=parents.map(p=>({keys:[p.keys[0],p.keys[2],p.keys[1]],parent:p}));
  const previousKnown=new Set(Object.keys(state.nodes));
  const validKeys=new Set(),full=new Set(state.full_native_choices.map(xs=>xs.join('/')));
  function score(keys,mark){return enumerate(inputs,frame,{keys},mark);}
  function select(keys,parent){
    if(parent) {
      const r=score(keys,parent.required_support),allowed=new Set(parent.planned_upper_ids);
      assert.ok(r.survivors.every(k=>allowed.has(Number(k.split(':')[1]))),'provisional upper set omitted a signed alternative');
      return r;
    }
    const used=new Set(keys.map(k=>Number(k.split(':')[0])));
    const remaining=[3,5,21,29,0,13,27,33,18,6,12,9,15,1,2,4,7,8,10,11,14,16,17,19,20,22,23,24,25,26,28,30,31,32,34,35].filter(k=>!used.has(k));
    assert.equal(new Set(remaining).size,36-used.size);
    let best;
    for(const mark of remaining.slice(0,8)) {
      const r=score(keys,mark);
      if(!best || r.survivors.length<best.survivors.length)best=r;
      if(!best.survivors.length)break;
    }
    return best;
  }
  function evaluate(keys) {
    const hosts=keys.map(k=>frame.bank.get(k));assert.ok(hosts.every(h=>h?.length===13));
    const direct=ops.direct(g,flags,hosts);
    if(direct.status==='excluded')return {status:'direct',proof:direct,
      checked_joins:ops.audit(g,flags,hosts,direct)};
    const derived=ops.local(g,flags,hosts,direct.strengthened);
    const env=makeEnvironment(g,derived.flags,hosts[0],hosts[1],hosts.slice(2),negative);
    const proof=solveMarkedIntersection(env,0,0);
    return {status:proof.status==='excluded'?'plane':'open',direct_positive:direct.additional,
      additional_exterior:derived.added,derived_flags_sha256:sha(derived.flags),proof,
      replay:proof.status==='excluded'?verifyMarkedLeaf(env,proof):null};
  }
  let waiting=false;
  for(let i=0;i<queue.length;i++) {
    const item=queue[i],keys=item.keys,token=keys.join('/');
    assert.ok(!validKeys.has(token));validKeys.add(token);previousKnown.delete(token);
    let node=state.nodes[token];
    if(item.parent && predecessor) {
      const r=predecessor.results.find(z=>z.keys.join('/')===item.parent.keys.join('/'));
      assert.ok(r,'hosted ancestor receipt omitted a fourth-host parent');
      if(r.physical.status==='join_contradiction'||r.intersection?.status==='excluded') {
        if(!node?.retired_by_ancestor) {
          if(!more()){waiting=true;continue;}
          node??={keys,results:{}};
          node.retired_by_ancestor={file:'plane-world-172.json',sha256:textHash(readFileSync(ancestorFile)),record:r};
          state.nodes[token]=node;state.units++;
        }
      }
    }
    if(node?.retired_by_ancestor)continue;
    if(!node) {
      if(!more()){waiting=true;continue;}
      if(keys.length===36) {
        if(!full.has(token)){state.full_native_choices.push(keys);full.add(token);state.units++;}
        state.nodes[token]={keys,full_native_only:true};continue;
      }
      const split=select(keys,item.parent);
      assert.ok(split);
      node={keys,split,results:{}};state.nodes[token]=node;state.units++;
    }
    assert.deepEqual(node.keys,keys);
    if(node.full_native_only)continue;
    assert.deepEqual(node.split.fixed,keys);
    assert.ok(Object.keys(node.results).every(k=>node.split.survivors.includes(k)));
    for(const k of node.split.survivors) {
      if(!node.results[k]) {
        if(!more()){waiting=true;continue;}
        node.results[k]=evaluate([...keys,k]);state.units++;
      }
      if(node.results[k].status==='open')queue.push({keys:[...keys,k],parent:null});
    }
  }
  // A newly available ancestor may supersede previously saved descendants.
  // Keep those immutable scientific results in the checkpoint as historical data.
  for(const token of previousKnown)assert.ok(Object.keys(state.nodes).some(t=>
    state.nodes[t].retired_by_ancestor && token.startsWith(t+'/')),'unreachable checkpoint node');
  state.complete=!waiting;
  state.note='A complete signed selection on 36 native marks is retained for full geometric verification.';
  if(state.units>begin) {
    const tmp=output+'.tmp';
    writeFileSync(tmp,JSON.stringify(state)+'\n',{flag:'wx'});renameSync(tmp,output);
  }
  console.log(JSON.stringify({world,previous_units:begin,units:state.units,processed:state.units-begin,
    complete:state.complete,retained_full_native_choices:state.full_native_choices.length}));
} finally {
  if(originalData)process.env.W102_NATIVE_59984=originalData;
  else delete process.env.W102_NATIVE_59984;
  rmSync(temp,{recursive:true,force:true});
}
