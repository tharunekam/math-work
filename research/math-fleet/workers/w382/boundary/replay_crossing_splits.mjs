/** Exhaustively classify one-pivot crossing arguments for both 45-site physical populations. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {boundaryTariffs} from './masked_partition_prices.mjs';

function projectedDownset(keys) {
  const flags=new Uint8Array(2**22);
  for (const row of keys) flags[row.early]=1;
  for(let bit=1;bit<flags.length;bit*=2) for(let base=0;base<flags.length;base+=bit*2)
    for(let i=base;i<base+bit;i++) flags[i]|=flags[i+bit];
  return flags;
}

function compareCrossingSplits(pop, price, previous, physical, ban) {
  const n=2**22, limit=40-pop, closed=projectedDownset(previous), critical=new Int32Array(n);
  const lines=Array.from({length:22},()=>[]);
  for (let u=0;u<22;u++) for(let v=u+1;v<22;v++) {
    const step=v-u, b=45+u-step, a=b-step;
    if(a<0||b>=45)continue;
    const lo=(a<32?1<<a:0)|(b<32?1<<b:0), hi=(a>=32?1<<(a-32):0)|(b>=32?1<<(b-32):0);
    lines[u].push({site:v,bit:1<<v,lo,hi,a,step});
    lines[v].push({site:u,bit:1<<u,lo,hi,a,step});
  }
  for(let w=0;w<n;w++) if(price[w]<=limit)closed[w]=1;
  for(let w=0;w<n;w++) if(!closed[w]) {
    for(let xs=w;xs;xs&=xs-1) {const bit=xs&-xs;if(closed[w^bit])critical[w]|=bit;}
  }
  const histogram=[0,0,0,0],fixtures=[[],[]],siteUse=Array.from({length:22},()=>[0,0]);
  const distinguish=new Set(), criticalHist=Array(23).fill(0);
  physical(pop,left=>{
    const mask=(n-1)^ban(left);
    if(closed[mask]){histogram[0]++;return;}
    const lo=left|0,hi=Math.floor(left/2**32),starts=critical[mask];
    let example=null,kind=3,np=0;for(let bits=starts;bits;bits&=bits-1)np++;criticalHist[np]++;
    for(let pivots=starts;pivots;pivots&=pivots-1) {
      const b=pivots&-pivots,p=31-Math.clz32(b);
      let remove=0;
      for(const edge of lines[p]) {
        if((lo&edge.lo)!==edge.lo||(hi&edge.hi)!==edge.hi||!(mask&edge.bit))continue;
        if(starts&edge.bit) {
          kind=1;example={left,available:mask,pivot:p,remove:edge.bit,original_pairs:[[edge.a,edge.step]]};break;
        }
        remove|=edge.bit;
      }
      if(kind===1)break;
      if(kind===3 && remove && closed[mask^remove]) {
        kind=2;example={left,available:mask,pivot:p,remove,original_pairs:lines[p].filter(e=>remove&e.bit).map(e=>[e.a,e.step])};
      }
    }
    histogram[kind]++;
    if(kind<=2){
      siteUse[example.pivot][kind-1]++;
      if(fixtures[kind-1].length<12&&!distinguish.has(mask)){
        fixtures[kind-1].push(example);distinguish.add(mask);
      }
    }
  });
  return {population:pop,threshold:limit,histogram,critical_histogram:criticalHist,first_pivot:siteUse,fixtures};
}

const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)));
const record=read('matrix/central-compatibility/crossing-split.json');
const ranks=read('../census/maxima-through-45.json').caps,shapes=read('pruned-projections.json');
const prices=boundaryTariffs(exactCap23().subarray(0,2**20),ranks).prices;
const rows=[22,21].map(p=>compareCrossingSplits(p,prices,shapes[p],physicalWords,numericTriple()));
assert.deepEqual(rows,record.integer_replay);
for(const row of rows) {
  const expected=row.population===21?8281508:265779;
  assert.equal(row.histogram.reduce((s,n)=>s+n,0),expected);
  for(const group of row.fixtures) for(const example of group) {
    for(const [a,d] of example.original_pairs) {
      const points=[a,a+d,a+2*d,a+3*d];
      assert(d>0 && points[0]>=0 && points[1]<45 && points[2]>=45 && points[3]<67);
      assert(points.slice(0,2).every(i=>Boolean(Math.floor(example.left/2**i)%2)));
      const ends=points.slice(2).map(i=>i-45);
      assert(ends.includes(example.pivot));
      assert(ends.some(i=>Boolean(example.remove&(1<<i))));
    }
  }
}
console.log(JSON.stringify(rows.map(({population,histogram})=>({population,histogram}))));
