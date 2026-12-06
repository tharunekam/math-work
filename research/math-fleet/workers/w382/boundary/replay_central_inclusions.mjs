/** Verify both sides of the finite inclusion classification and read the original population census. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';

const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const summary = {...read('matrix/central-compatibility/physical-12-16-18.json'),
  20: read('matrix/central-compatibility/physical-20.json')};
for(const width of [12,16,18,20]){
  const data=read('matrix/central-compatibility/'+width+'.json');
  const bound=2**width, full=bound-1, negative=new Uint8Array(bound), positive=new Uint8Array(bound);
  const check=(left,right)=>{
    assert.equal(left.toString(2).replaceAll('0','').length,20);
    const board=BigInt(left)|(BigInt(right)<<45n);
    for(let d=1n;3n*d<90n;d++)assert.equal(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)),0n);
  };
  for(const {core,necessity} of data.minimal){
    const bits=[];
    for(let j=0;j<width;j++)if(core&(1<<j))bits.push(j);
    assert.deepEqual(necessity.map(x=>x[0]),bits);
    for(const [j,left] of necessity)check(left,core^(1<<j));
    const more=full^core;
    for(let m=more;;m=(m-1)&more){negative[m|core]=1;if(!m)break;}
  }
  for(const {word,left} of data.maximal){
    check(left,word);
    for(let m=word;;m=(m-1)&word){positive[m]=1;if(!m)break;}
  }
  const counts={};
  for(let w=0;w<bound;w++){
    let free=true;
    for(let d=1;3*d<width;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){free=false;break;}
    if(!free){assert.equal(positive[w],0);continue;}
    assert.equal(positive[w]+negative[w],1);
    const k=w.toString(2).replaceAll('0','').length;
    const row=(counts[k]??={all:0,compatible:0,excluded:0});
    row.all++;row.compatible+=positive[w];row.excluded+=negative[w];
  }
  assert.deepEqual(counts,data.counts);
  const keys=new Set(),blockedKeys=new Set(),hist={};
  let profiles=0,blocked=0;
  physicalWords(21,w=>{
    const code=w%bound;
    keys.add(code);profiles++;
    if(negative[code]){
      blockedKeys.add(code);blocked++;
      const k=code.toString(2).replaceAll('0','').length;hist[k]=(hist[k]??0)+1;
    }
  });
  assert.deepEqual({width,profiles,classes:keys.size,blocked,blocked_classes:blockedKeys.size,
    by_central_population:hist},summary[width]);
  console.log(JSON.stringify(summary[width]));
}
