/** Reconstruct every middle pattern for four complete original first halves. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {numericTriple,popcount} from './prefix_maxima.mjs';
import {crossingRules} from './screen_prefixes.mjs';
import {tailBans} from './raw_split.mjs';
import {lateRows,tailProof,validateTail} from './verify_tail.mjs';

function originalMiddleForest(word, population) {
  const full=2**22-1, fullTail=2**23-1, available=full^numericTriple()(word),
    lo=word|0, hi=Math.floor(word/2**32), rows=lateRows();
  const edges=crossingRules(22).filter(([l,h,r])=>(lo&l)===l&&(hi&h)===h&&(available&r)===r).map(x=>x[2]);
  const cases=[],stats={word,population,open_middle_sites:popcount(available),possible_submasks:2**popcount(available),
    dense_middle:0,valid_prefix67:0,direct_room:0,physical_cases:0,packing_nodes:0,packing_leaves:0};
  for(let q=available;q;q=(q-1)&available){
    const demand=41-population-popcount(q);
    if(demand>14)continue;
    let free=true;
    for(let d=1;3*d<22;d++)if(q&(q>>>d)&(q>>>(2*d))&(q>>>(3*d))){free=false;break;}
    if(!free)continue;
    stats.dense_middle++;
    if(edges.some(r=>(q&r)===r))continue;
    stats.valid_prefix67++;
    const m=fullTail^tailBans(word,q);
    if(popcount(m)<demand){stats.direct_room++;continue;}
    const f=tailProof(word,q,m,demand,rows);
    validateTail(word,q,m,demand,f,rows);
    cases.push([word,q,m,demand,f]);stats.physical_cases++;stats.packing_nodes+=f.length;
    stats.packing_leaves+=f.filter(node=>node[1]===0).length;
  }
  return {stats,cases};
}

const read=name=>readFileSync(new URL(name,import.meta.url));
const plan=JSON.parse(read('middle/manifest.json'));
for(const expected of plan){
  const proof=originalMiddleForest(expected.word,expected.population);
  assert.deepEqual(proof.stats,expected.stats);
  const bytes=read('middle/'+expected.file);
  assert.equal(createHash('sha256').update(bytes).digest('hex'),expected.sha256);
  assert.deepEqual(proof.cases,bytes.toString('utf8').trim().split('\n').map(JSON.parse));
  console.log(JSON.stringify(proof.stats));
}
