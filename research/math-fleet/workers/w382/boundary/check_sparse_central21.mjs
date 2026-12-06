/** Rebuild the sparse central population case from its two dense tail catalogues. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {anchoredSearch} from './check_fixed_right_classes.mjs';

function sparseTails(n,k,caps){
 const out=[],rules=Array.from({length:n},()=>[]);
 for(let p=0;p<n;p++)for(let d=1;p>=2*d&&p+d<n;d++)rules[p].push([2**(p-2*d)+2**(p-d),2**(p+d)]);
 let nodes=0;
 function visit(i,word,bans,need){
  nodes++;
  if(!need){out.push(word);return;}
  if(caps[n-i]<need)return;
  visit(i+1,word,bans,need);
  if(Math.floor(bans/2**i)%2)return;
  let b=BigInt(bans);for(const [required,ex] of rules[i])if((BigInt(word)&BigInt(required))===BigInt(required))b|=BigInt(ex);
  visit(i+1,word+2**i,Number(b),need-1);
 }
 visit(0,0,0,k);out.sort((a,b)=>a-b);return {words:out,nodes};
}

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const ranks=read('../census/maxima-through-45.json').caps,small=exactCap23().subarray(0,2**20);
const record=read('matrix/sparse-central-twenty-one.json');
const exact=read('matrix/sparse-central-tails.json'),checks=read('matrix/sparse-central-closures.json');
const byTail=new Map(checks.map(x=>[x.tail,x]));
const all=[];
let trials=0,closures=0;
for(const k of [18,19]){
  const generated=sparseTails(33,k,ranks);
  const tails=exact.filter(row=>row.k===k);
  assert.deepEqual(generated.words,tails.map(r=>r.tail));
  assert.equal(generated.nodes,record.exact_tails.find(r=>r.population===k).search_states);
  const fronts=Array.from({length:4096},(_,v)=>v).filter(v=>v.toString(2).replaceAll('0','').length===21-k);
  for(const {tail,words} of tails){
    const local=[];
    for(const u of fronts){
      trials++;
      const w=BigInt(4096*tail+u);let free=true;
      for(let d=1n;3n*d<45n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d))){free=false;break;}
      if(free)local.push(Number(w));
    }
    assert.deepEqual(local,words);
    all.push(...local);
    if(local.length){
      const result={tail,...anchoredSearch(local,20,small,new Map(),ranks,true)};
      assert.deepEqual(result,byTail.get(tail));
      closures+=result.nodes;
    }
  }
}
all.sort((a,b)=>a-b);
const census=[];
physicalWords(21,w=>{if((w%4096).toString(2).replaceAll('0','').length<=3)census.push(w);});
assert.deepEqual(all,census);
assert.equal(trials,235796);assert.equal(all.length,1303);assert.equal(closures,781563);
console.log(JSON.stringify({tails:exact.length,words:all.length,trials,closures}));
