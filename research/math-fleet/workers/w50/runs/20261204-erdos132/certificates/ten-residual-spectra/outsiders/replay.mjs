import {readFileSync} from "node:fs";
import {dirname,join} from "node:path";
import {fileURLToPath} from "node:url";
import assert from "node:assert/strict";
import {modularCandidates} from "./modular-candidates.mjs";
import {irreduciblePin} from "./factor-test.mjs";
import {exactSurvivors} from "./lift.mjs";
import {exactArithmetic} from "./field-arithmetic.mjs";
const here=dirname(fileURLToPath(import.meta.url));
const input=JSON.parse(readFileSync(join(here,"model-inputs.json")));
const total={};
let identities=0,descriptors=0,roots=0;
for(const {id,branch,word,field,measured} of input){
  const q=exactArithmetic(word,field,10),t=q.from(["0","1"]);
  const value=p=>p.reduceRight((s,a)=>q.add(q.mul(s,t),q.from(a)),q.zero);
  assert.equal(value(measured.minimal),q.zero);assert.equal(q.from(field.lengths[0]),q.one);
  assert.equal(q.from(field.lengths[measured.generator]),t);
  assert.deepEqual(measured.lengths.map(value),field.lengths.map(q.from));
  const finite=modularCandidates(word,field,40000), proven=exactSurvivors(word,field,finite,exactArithmetic);
  const ir=irreduciblePin(field.f);assert.ok(ir);
  const summary=finite.branches.map(b=>({root:b.root,tested:b.tested,live:b.live,old:b.old,nonold:b.retainedDistinct,three_sites:b.out}));
  const out={original:id,branch,splitting_prime:finite.prime,irreducibility_certificate:ir,all_roots:summary,...proven};
  assert.deepEqual(out,JSON.parse(readFileSync(join(here,"models",String(id).padStart(3,"0")+"-"+branch+".json"))));
  identities+=proven.exact_spoke_difference_checks;roots+=summary.length;descriptors+=summary.reduce((s,b)=>s+b.tested,0);
  for(const [k,count] of Object.entries(proven.thirteen_and_adjacent_profiles)) total[k]=(total[k]||0)+count;
}
assert.equal(input.length,21);assert.equal(identities,78452);assert.equal(roots,65);assert.equal(descriptors,1549576);
assert.equal(Object.entries(total).filter(([k])=>+k.split("/")[0]>=11&&+k.split("/")[1]<5).length,0);
console.log(JSON.stringify({model_branches:input.length,split_roots:roots,raw_descriptors:descriptors,exact_gap_identities:identities,profiles:total},null,2));
