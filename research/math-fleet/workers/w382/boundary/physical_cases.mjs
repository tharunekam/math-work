import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {witnesses} from './right_witnesses.mjs';
import {popcount, numericTriple} from './prefix_maxima.mjs';
import {prefixWitnesses} from './screen_prefixes.mjs';
import {exactCap23} from './raw_split.mjs';

function makeRightOracle(threshold,maxima,tails,earlyWitness,cap23) {
  const n=2**22,full=2**23-1,baseRows=[],tailRows=Array.from({length:23},()=>[]);
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    const third=a+2*d,last=a+3*d;if(last<22)continue;
    let early=0,late=0;
    for(const i of [a,a+d,third])if(i<22)early|=1<<i;else late|=1<<(i-22);
    if(third<22)baseRows.push([early,1<<(last-22)]);
    else tailRows[third-22].push([early,late,1<<(last-22)]);
  }
  const layouts=new Map(),cache=new Map();
  const stats={queries:0,remembered:0,prefixes:0,original_hits:0,deletion_nodes:0,rejections:0};
  function layout(q){
    const old=layouts.get(q);if(old)return old;
    let allowed=full;
    for(const [selected,excluded] of baseRows)if((q&selected)===selected)allowed&=~excluded;
    const byThird=tailRows.map(rows=>rows.filter(([early])=>(q&early)===early)
      .map(([,late,excluded])=>[late,excluded]));
    const result={allowed,byThird};
    if(layouts.size>=4096)layouts.clear();layouts.set(q,result);return result;
  }
  function extend(q,allow){
    stats.prefixes++;const need=threshold-popcount(q);
    if(need<0)throw Error('early prefix exceeds threshold');
    let t=tails[q]&allow,n=popcount(t);
    if(n>=need){while(n>need){t&=t-1;n--;}stats.original_hits++;return t;}
    const geom=layout(q);
    function search(rem,chosen,k){
      stats.deletion_nodes++;
      if(k===0)return chosen;
      if(cap23[rem]<k)return -1;
      const bit=rem&-rem,pos=31-Math.clz32(bit),next=chosen|bit;
      let retained=rem^bit;
      for(const [required,excluded] of geom.byThird[pos])if((next&required)===required)retained&=~excluded;
      const on=search(retained,next,k-1);
      return on>=0?on:search(rem^bit,chosen,k);
    }
    return search(allow&geom.allowed,0,need);
  }
  return {stats,find(early,late){
    stats.queries++;const key=early+n*late;
    if(cache.has(key)){stats.remembered++;return cache.get(key);}
    let result=null;const first=earlyWitness[early];
    if(first>=0){
      let t=extend(first,late);if(t>=0)result=[first,t];
      for(let q=early;!result && q;q=(q-1)&early){
        if(q===first||maxima[q]<threshold)continue;
        t=extend(q,late);if(t>=0)result=[q,t];
      }
    }
    if(!result)stats.rejections++;
    if(cache.size>=500000)cache.clear();
    cache.set(key,result);return result;
  }};
}

function crossRows90(){
  const list=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    if(a>=45||a+3*d<45)continue;
    let lo=0,hi=0,e=0,t=0;const right=[];
    for(const i of [a,a+d,a+2*d,a+3*d]){
      if(i<32)lo|=1<<i;else if(i<45)hi|=1<<(i-32);
      else if(i<67){e|=1<<(i-45);right.push(i-45);}
      else{t|=1<<(i-67);right.push(i-45);}
    }
    list.push({lo,hi,e,t,a,d,right});
  }
  return list.sort((l,r)=>l.right.length-r.right.length || l.d-r.d || l.a-r.a);
}
function physicalTree(w,threshold,oracle,rules,ban){
  const lo=w|0,hi=Math.floor(w/2**32),shape=(2**22-1)^ban(w),full=2**23-1,radix=2**22;
  const live=rules.filter(r=>(lo&r.lo)===r.lo&&(hi&r.hi)===r.hi);
  const visited=new Map(),records=[];let leaves=0,branches=0,repeat=0,depth=0;
  function visit(e,t,height){
    const available=e+radix*t;depth=Math.max(depth,height);
    if(visited.has(available)){repeat++;return;}
    const witness=oracle.find(e,t);
    if(!witness){leaves++;records.push([available]);}
    else{
      const [q,z]=witness;
      if((q&e)!==q ||(z&t)!==z||popcount(q)+popcount(z)!==threshold)throw Error('invalid occupancy witness');
      const r=live.find(row=>(row.e&q)===row.e&&(row.t&z)===row.t);
      if(!r)throw Error('potential 41-point counterexample '+[w,q,z]);
      for(const i of r.right){if(i<22)visit(e^(1<<i),t,height+1);else visit(e,t^(1<<(i-22)),height+1);}
      branches++;records.push([available,r.a,r.d]);
    }
    visited.set(available,records.length-1);
  }
  visit(shape,full,0);
  return {left:w,threshold,records,leaves,branches,repeat,depth};
}

function replayPhysicalTree(record,certify,ban) {
  const {left,threshold,records}=record,word=BigInt(left),proved=new Set();
  let leaves=0,branches=0;
  for(const entry of records){const [available,a,d]=entry,m=BigInt(available);
    if(proved.has(available)||m<0n||m>=2n**45n)throw Error('invalid state identity');
    if(entry.length===1){certify(available,threshold);leaves++;}
    else{
      if(entry.length!==3||!Number.isInteger(a)||!Number.isInteger(d)||a<0||d<=0||a>=45||a+3*d>=90||a+3*d<45)
        throw Error('invalid crossing progression');
      for(let i=a;i<=a+3*d;i+=d){
        if(i<45){if(!(word&(1n<<BigInt(i))))throw Error('left origin is absent');}
        else {const bit=1n<<BigInt(i-45);if(!(m&bit)||!proved.has(Number(m-bit)))throw Error('missing actual child');}
      }
      branches++;
    }
    proved.add(available);
  }
  if(records.at(-1)[0]!==((2**22-1)^ban(left))+(2**23-1)*2**22)throw Error('different original root');
  if(leaves!==record.leaves||branches!==record.branches)throw Error('incorrect record count');
}

function checkedRight(available,threshold,caps,subproblemLimit=3000) {
  const width=45, rules=Array.from({length:width},()=>[]);
  const bits=Array.from({length:width},(_,i)=>i<32?[1<<i,0]:[0,1<<(i-32)]);
  for(let third=0;third<width;third++)for(let d=1;2*d<=third&&third+d<width;d++){
    let lo=0,hi=0;for(const i of [third-2*d,third-d,third]){lo|=bits[i][0];hi|=bits[i][1];}
    rules[third].push([lo,hi,...bits[third+d]]);
  }
  function search(i,lo,hi,bl,bh,need){
    if(!need)throw Error("physical projection admitted a forbidden target");
    if(i===width||caps[width-i]<need)return [1,1,0];
    // For every remaining interval charge the smaller of its ordinary
    // capacity and its actual number of unbanned physical positions.
    const remain=width-i;
    function room(begin,end){
      const len=end-begin;
      if(!len)return 0;
      function below(a,b,x){
        if(a===b)return 0;
        const widthMask=b-a===32?0xffffffff:(2**(b-a)-1);
        return popcount((x>>>a)&widthMask);
      }
      const blocked=below(Math.min(begin,32),Math.min(end,32),bl)+below(Math.max(0,begin-32),Math.max(0,end-32),bh);
      return Math.min(caps[len],len-blocked);
    }
    if(room(i,45)<need)return [1,1,0];
    const widths=[6,11,16];
    for(const k of widths){
      const mid=Math.min(i+k,45);if(room(i,mid)+room(mid,45)<need)return [1,1,0];
    }
    let [nodes,pieces,joins]=search(i+1,lo,hi,bl,bh,need);
    const [l,h]=bits[i];
    if(!(bl&l)&&!(bh&h)){
      const nl=lo|l,nh=hi|h;let nbl=bl,nbh=bh;
      for(const [tl,th,el,eh] of rules[i])if((nl&tl)===tl&&(nh&th)===th){nbl|=el;nbh|=eh;}
      const [n,u,j]=search(i+1,nl,nh,nbl,nbh,need-1);nodes+=n;pieces+=u;joins+=j;
    }
    nodes++;
    if(nodes<=subproblemLimit){return [nodes,1,0];}
    return [nodes,pieces,joins+1];
  }
  const missing=(2**45-1)-available;
  const [nodes,units,joins]=search(0,0,0,missing|0,Math.floor(missing/2**32),threshold);
  return {available,threshold,nodes,units,joins};
}

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url)));
if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const expected = read('physical-cases.json');
  const {maxima, tails} = witnesses();
  const cap23 = exactCap23(), caps = read('../census/maxima-through-45.json').caps;
  const rules = crossRows90(), ban = numericTriple(), examples = read('fixed-crossings.json');
  for (const population of [22, 21]) {
    const threshold = 41 - population;
    const words = examples[population].examples.map(example => example[0]);
    if (population === 22) words.push(16032719005879);
    const oracle = makeRightOracle(threshold, maxima, tails, prefixWitnesses(maxima, threshold), cap23);
    const leaves = new Map();
    const cases = words.map(word => {
      const candidate = physicalTree(word, threshold, oracle, rules, ban);
      replayPhysicalTree(candidate, (mask, k) => {
        if (!leaves.has(mask)) leaves.set(mask, checkedRight(mask, k, caps));
      }, ban);
      return candidate;
    });
    assert.deepEqual(cases, expected[population].cases);
    assert.deepEqual([...leaves.values()], expected[population].leaves);
    console.log(JSON.stringify({population, cases: cases.length, local_bounds: leaves.size,
      physical_nodes: [...leaves.values()].reduce((n, leaf) => n + leaf.nodes, 0)}));
  }
}
