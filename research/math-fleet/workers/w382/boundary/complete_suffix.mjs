/** Enumerate every original physical right half using a depth-limited
 * deletion bound certified by SuffixCapacity.lean. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';
import {popcount} from './prefix_maxima.mjs';
import {dynamicMiddle} from './dynamic_suffix.mjs';

function finiteRefinement(maxFuel) {
  const size=2**23, rowId=new Uint8Array(size), rows=[[]];
  for(let d=1;3*d<23;d++)for(let a=0;a+3*d<23;a++)
    rows.push([1<<a,1<<(a+d),1<<(a+2*d),1<<(a+3*d)]);
  let values=new Uint8Array(size);
  for(let m=1;m<size;m++){
    values[m]=Math.min(14,popcount(m));
    let offset=1;
    for(let d=1;3*d<23;d++){
      const starts=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d));
      if(starts){rowId[m]=offset+31-Math.clz32(starts);break;}
      offset+=23-3*d;
    }
  }
  const stats=[],levels=[values];
  for(let depth=1;depth<=maxFuel;depth++){
    const upper=values.slice();let improved=0, units=0;
    for(let m=1;m<size;m++)if(rowId[m]){
      const [a,b,c,d]=rows[rowId[m]],best=Math.max(values[m^a],values[m^b],values[m^c],values[m^d]);
      if(best<upper[m]){units+=upper[m]-best;improved++;upper[m]=best;}
    }
    stats.push({depth,improved,units});values=upper;levels.push(upper);
    if(!improved)break;
  }
  return {levels,stats};
}

function lastBlock(capacity) {
  const rules = Array.from({length:23},(_,j) => {
    const site = 67+j, rows=[];
    for(let step=1;2*step<=site && site+step<90;step++){
      const mask=[0,0,0,0];
      for(const source of [site-2*step,site-step]){
        if(source<32)mask[0]|=1<<source;
        else if(source<45)mask[1]|=1<<(source-32);
        else if(source<67)mask[2]|=1<<(source-45);
        else mask[3]|=1<<(source-67);
      }
      rows.push([...mask,1<<(j+step)]);
    }
    return rows;
  });
  const conditional = Array.from({length:23},()=>[]);
  const immediate = new Int32Array(23);
  return function complete(left,middle,available,needed) {
    const low=left|0,high=Math.floor(left/2**32);
    for(let bits=available;bits;bits&=bits-1){
      const j=31-Math.clz32(bits&-bits),live=conditional[j];
      live.length=0;let blocked=0;
      for(const rule of rules[j]){
        const [a,b,c,d,target]=rule;
        if((a&low)!==a || (b&high)!==b || (middle&c)!==c || (available&d)!==d)continue;
        if(d)live.push(rule);else blocked|=target;
      }
      immediate[j]=blocked;
    }
    let states=0;
    function visit(selected,remaining,demand){
      states++;
      if(demand===0)throw Error('physical 41-site witness: '+[left,middle,selected]);
      if(capacity[remaining]<demand)return;
      if(!remaining)throw Error('positive capacity for empty mask');
      const bit=remaining&-remaining,site=31-Math.clz32(bit),rest=remaining^bit,on=selected|bit;
      visit(selected,rest,demand);
      let excluded=immediate[site];
      for(const rule of conditional[site])if((on&rule[3])===rule[3])excluded|=rule[4];
      visit(on,rest&~excluded,demand-1);
    }
    visit(0,available,needed);
    return states;
  };
}

const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url)));
const sha = values => createHash('sha256').update(values).digest('hex');

function complete(population) {
  assert([21,22].includes(population));
  const result=read('direct/native.json'), depth=result.levels;
  const {levels,stats}=finiteRefinement(depth);
  assert.deepEqual(stats,result.depths.slice(0,depth));
  const cap=levels[depth], finish=lastBlock(cap);
  assert.equal(sha(cap),result.depth_sha256[depth]);
  const ranges=population===21?read('../census/population21/manifest.json').chunks:[{stop:265779}];
  let index=0,seen=0,tail,scan;
  function reset(){
    tail={prefixes:0,states:0,longest:0};
    scan=dynamicMiddle(population,cap,(w,q,m,k)=>{
      const n=finish(w,q,m,k);tail.prefixes++;tail.states+=n;tail.longest=Math.max(tail.longest,n);
    });
  }
  reset();
  physicalWords(population,w=>{
    scan.check(w);
    if(++seen===ranges[index].stop){
      const expected=population===21?result.parts[index]:result.population22;
      assert.deepEqual(scan.stats,expected.middle);
      assert.deepEqual(tail,expected.tail);
      console.log(JSON.stringify({population,segment:index,physical:scan.stats.physical_left,
        middle_states:scan.stats.states,tail_states:tail.states}));
      index++;
      if(index<ranges.length)reset();
    }
  });
  assert.equal(index,ranges.length);
}
export {finiteRefinement,lastBlock};
if(process.argv[1]===fileURLToPath(import.meta.url))complete(Number(process.argv[2]));
