#!/usr/bin/env node
// Reuse the existing exact search and its independently partitioned second pass.
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import vm from 'node:vm';
import {allWitnessRows} from '../../search/all-witnesses.mjs';

const original = await readFile(new URL('../../search/build-shards.mjs', import.meta.url), 'utf8');
const start = original.indexOf('function primesThrough(');
const end = original.indexOf('function genPacket(');
assert.ok(start >= 0 && end > start);
let search = original.slice(start, end);
function change(before, after) {
  assert.equal(search.split(before).length, 2, before);
  search = search.replace(before, after);
}

change('++stats.tailChecks;', `++stats.tailChecks;
  if (reciprocity && lo>=5n && (r*z)%24n !== z%24n) {
    stats.reciprocity=(stats.reciprocity??0)+1;
    return true;
  }`);
change('  if (m===2) {', `  if ((z-r)**BigInt(m)<BigInt(m)**BigInt(m)*r**BigInt(m-1)) {
    stats.mean=(stats.mean??0)+1; return true;
  }
  if (m===2) {`);
change('const top=(LIMIT-1n)/a;', `const top=(LIMIT-1n)/a;
        if ((2n*a-s+1n)**BigInt(m)*top < (s*BigInt(m))**BigInt(m) &&
            open.every(d=>BigInt(d)<=PRIMES[i]**BigInt(m))) return cost;`);
change('if (!rejectTail(m,r,', `stats.trials=(stats.trials??0)+1;
              const lo=PRIMES[i];
              const low=lo>97n?2305567963945518424753102147331756070n:
                lo>53n?32589158477190044730n:lo>37n?7420738134810n:
                lo>23n?223092870n:lo>13n?30030n:lo>7n?210n:lo>3n?6n:1n;
              if(gcd(r,low)!==1n)continue;
              if (!rejectTail(m,r,`);
const setup = original.slice(0, original.indexOf('const CORES ='));
const cores = new Map([...allWitnessRows()].map(([d,rows])=>[d,rows.map(([k])=>BigInt(k))]));
const summarize = `
  const first=collect(400);
  const marked=new Map(first.rows.map(r=>[r.a,r]));
  if(marked.size!==first.rows.length)throw Error('duplicate cut');
  const second=collect(400,marked);
  for(const [key,n] of Object.entries(first.stats)) {
    if(key!=='hit' && second.stats[key]!==n)throw Error('forest replay mismatch: '+key);
  }
  if(second.stats.hit!==marked.size)throw Error('missed cut');
  ({arithmetic:first.stats,independently_composed:second.stats,marked:marked.size,
    max_nodes_per_partition:Math.max(...second.parts)});
`;
const results={};
for(const reciprocity of [false,true]){
  results[reciprocity?'with_mod24':'baseline']=vm.runInNewContext(setup+search+summarize,
    {process:{argv:['--all-witnesses','--two-budget','--stride']}, CORES:cores, reciprocity});
}
assert.equal(results.baseline.arithmetic.smallPrimeVisits,69878);
assert.equal(results.with_mod24.arithmetic.smallPrimeVisits,40834);
assert.equal(results.with_mod24.arithmetic.reciprocity,4361);
console.log(JSON.stringify(results,null,2));
