/** Compare two independent left enumerations, then search every original right continuation. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from './physical_words.mjs';
import {maskCapacities} from './catalogue_search.mjs';
import {censusFront} from './replay_front21.mjs';

function largerPopulations(physical) {
 const rows=Array.from({length:45},()=>[]);
 for(let d=1;d<=14;d++)for(let a=0;a+3*d<45;a++){
  const points=[a,a+d,a+2*d,a+3*d];for(const target of points){let lo=0,hi=0;for(const p of points)if(p!==target)p<32?lo|=1<<p:hi|=1<<(p-32);rows[target].push([lo,hi]);}
 }
 const extend=(w,fn)=>{const lo=w|0,hi=Math.floor(w/2**32);for(let j=0;j<45;j++)if(!(j<32?lo&(1<<j):hi&(1<<(j-32))) && !rows[j].some(([a,b])=>(lo&a)===a && (hi&b)===b))fn(w+2**j,j)};
 const high=new Map(),top=new Map();let n=0;physical(22,w=>{const idx=n++;extend(w,(x,j)=>{const r=high.get(x)??[];r.push([idx,j]);high.set(x,r)})});for(const [w,x] of high){if(x.length!==23)throw Error('missing 23 parent');extend(w,(u,j)=>{const r=top.get(u)??[];r.push([w,j]);top.set(u,r)})}for(const [w,x] of top){if(x.length!==24)throw Error('missing 24 parent');extend(w,()=>{throw Error('25 reached')})}return{p23:[...high].sort((a,b)=>a[0]-b[0]),p24:[...top].sort((a,b)=>a[0]-b[0])}}

function rightForLeft(word,need,caps,rank) {
 const lo=word|0,hi=Math.floor(word/2**32), rules=Array.from({length:45},()=>[]);let banLo=0,banHi=0;
 for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
  if(a+3*d<45)continue;const right=[];let possible=true;
  for(let h=0;h<4;h++){const t=a+h*d;if(t>=45)right.push(t-45);else if(!(t<32?lo&(1<<t):hi&(1<<(t-32)))){possible=false;break;}}
  if(!possible)continue;const end=right.pop(),bl=end<32?1<<end:0,bh=end>=32?1<<(end-32):0;
  if(!right.length){banLo|=bl;banHi|=bh;continue;}
  const trig=right.pop();let checkLo=0,checkHi=0;for(const t of right){if(t<32)checkLo|=1<<t;else checkHi|=1<<(t-32)}rules[trig].push([checkLo,checkHi,bl,bh]);
 }
 const mask=2**20-1;let nodes=0,witness=null;
 const tariff=(v,n)=>{let x=v,sum=0;for(let k=0;k<n;k+=20){sum+=rank[x&mask];x=Math.floor(x/2**20)}return sum};
 function visit(p,lp,hp,bl,bh,k){nodes++;if(k===0){witness=(lp>>>0)+2**32*(hp>>>0);return true}const n=45-p;if(caps[n]<k)return false;
  const free=Math.floor(((~bl>>>0)+2**32*((~bh)&8191))/2**p), rem=n%20;
  if(tariff(free,n)<k || rank[free%2**rem]+tariff(Math.floor(free/2**rem),n-rem)<k)return false;
  if(visit(p+1,lp,hp,bl,bh,k))return true;
  if(p<32?bl&(1<<p):bh&(1<<(p-32)))return false;
  let nl=bl,nh=bh;for(const [l,h,b1,b2] of rules[p])if((l&lp)===l&&(h&hp)===h){nl|=b1;nh|=b2}
  return visit(p+1,p<32?lp|1<<p:lp,p>=32?hp|1<<(p-32):hp,nl,nh,k-1);
 }visit(0,0,0,banLo,banHi,need);return {nodes,witness};}

const read=path=>readFileSync(new URL(path,import.meta.url));
const meta=JSON.parse(read('./dense-populations.json'));
const caps=JSON.parse(read('./maxima-through-45.json')).caps;
const rank=maskCapacities(20);
const populations=largerPopulations(physicalWords);
for(const p of [24,23]){
  const words=populations['p'+p].map(([word])=>word);
  const expected=meta.populations[p], observed=new Set();
  const front=censusFront(p,caps,rank,(_,visit)=>words.forEach(visit),
    Array.from({length:4096},(_,k)=>k),w=>observed.add(w));
  assert.deepEqual([...observed].sort((a,b)=>a-b),words);
  assert.equal(words.length,expected.count);
  assert.equal(front.filter(r=>r.profiles).length,expected.nonempty_initial_keys);
  assert.equal(front.reduce((a,r)=>a+r.nodes,0),expected.front_nodes);
  const records=words.map(w=>{
    const {nodes,witness}=rightForLeft(w,41-p,caps,rank);
    assert.equal(witness,null);
    return [w,nodes];
  });
  assert.equal(records.reduce((a,r)=>a+r[1],0),expected.suffix_nodes);
  const data=records.map(r=>r.join('\t')).join('\n')+'\n';
  assert.equal(data,read('./dense'+p+'.tsv').toString('ascii'));
  assert.equal(createHash('sha256').update(data).digest('hex'),expected.words_tsv_sha256);
  console.log(JSON.stringify({population:p,physical:words.length,front_nodes:expected.front_nodes,
    suffix_nodes:expected.suffix_nodes,global_bound:40}));
}
