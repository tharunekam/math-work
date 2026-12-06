/** Check exact compatibility through site 67 and one full physical witness at each surviving prefix. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {crossingRules,prefixWitnesses} from './screen_prefixes.mjs';
import {popcount,numericTriple} from './prefix_maxima.mjs';
import {witnesses} from './right_witnesses.mjs';
const sha=b=>createHash('sha256').update(b).digest('hex');

function crossingScreen(maxima,tails,threshold,consume) {
  const possible=prefixWitnesses(maxima,threshold),rules=crossingRules(22),ban=numericTriple(),full=2**22-1;
  const stats={total:0,forward:0,compatible:0,dead:0,visited:0,splits:0,cached:0,max_nodes:0,
    physical_witnesses:0,earliest_crossing:[0,0,0,0],max_witness_checks:0};
  // Each admissible prefix has a concrete 23-site continuation in the original
  // maximum table. The opposite half can invalidate this extension only
  // through a progression meeting both halves.
  const crossing=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    if(a>=45||a+3*d<67)continue;
    let ll=0,lh=0,q=0,t=0,degree=0;
    for(let site=a,j=0;j<4;j++,site+=d){
      if(site<32)ll|=1<<site;else if(site<45)lh|=1<<(site-32);
      else{degree++;if(site<67)q|=1<<(site-45);else t|=1<<(site-67);}
    }
    crossing.push({ll,lh,q,t,a,d,degree});
  }
  const examples=[];
  function left(w) {
    stats.total++;const available=full^ban(w);
    if(possible[available]<0)return;
    stats.forward++;
    const lo=w|0,hi=Math.floor(w/2**32),edges=rules.filter(([l,h,r])=>(lo&l)===l&&(hi&h)===h&&(available&r)===r).map(x=>x[2]);
    const impossible=new Set();let nodes=0;
    function visit(m){
      nodes++;const q=possible[m];if(q<0){stats.dead++;return -1;}
      if(impossible.has(m)){stats.cached++;return -1;}
      const edge=edges.find(e=>(q&e)===e);
      if(edge===undefined)return q;
      stats.splits++;
      for(let bits=edge;bits;bits&=bits-1){const child=visit(m^(bits&-bits));if(child>=0)return child;}
      impossible.add(m);return -1;
    }
    const q=visit(available);stats.visited+=nodes;stats.max_nodes=Math.max(stats.max_nodes,nodes);
    if(q<0)return;
    stats.compatible++;
    let t=tails[q],n=popcount(q)+popcount(t);
    if(n!==maxima[q]||n<threshold)throw Error('incomplete right witness');
    // Deletion preserves freedom and fixes the size at exactly threshold.
    while(n>threshold){if(!t)throw Error('target smaller than early prefix');t&=t-1;n--;}
    let tested=0,hit;
    for(const e of crossing){tested++;if((lo&e.ll)===e.ll&&(hi&e.lh)===e.lh&&(q&e.q)===e.q&&(t&e.t)===e.t){hit=e;break;}}
    if(!hit)throw Error('found a 41-point physical counterexample: '+[w,q,t]);
    stats.max_witness_checks=Math.max(stats.max_witness_checks,tested);stats.physical_witnesses++;
    stats.earliest_crossing[hit.degree]++;if(examples.length<12)examples.push([w,q,t,hit.a,hit.d]);
    consume(w,q,t,hit.a,hit.d);
  }
  return {left,stats,examples};
}

function packStream(){const bytes=new Uint8Array(18*65536),view=new DataView(bytes.buffer),parts=[];let n=0,total=0;function flush(){if(n){parts.push({records:n,sha256:sha(bytes.subarray(0,18*n))});n=0;}}return {put(w,q,t,a,d){const i=18*n;view.setUint32(i,w>>>0,true);view.setUint32(i+4,Math.floor(w/2**32),true);view.setUint32(i+8,q,true);view.setUint32(i+12,t,true);bytes[i+16]=a;bytes[i+17]=d;total++;if(++n===65536)flush();},end(){flush();return {records:total,block_records:65536,parts};}};}
const {maxima,tails}=witnesses();
const expected=JSON.parse(readFileSync(new URL('fixed-crossings.json',import.meta.url)));
for(const population of [21,22]){
  const pack=packStream(),screen=crossingScreen(maxima,tails,41-population,pack.put);
  physicalWords(population,screen.left);
  assert.deepEqual({stats:screen.stats,examples:screen.examples,certificate:pack.end()},expected[population]);
  console.log(JSON.stringify({population,...screen.stats}));
}
