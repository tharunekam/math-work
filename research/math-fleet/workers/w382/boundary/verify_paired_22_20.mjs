/** Enumerate the 20-point halves that can meet an original 22-point half. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
const read = name => readFileSync(new URL(name,import.meta.url));
const digest = bytes => createHash('sha256').update(bytes).digest('hex');
function reflect45(w) {
  let reversed=0;
  for(let site=0;site<45;site++){reversed=2*reversed+w%2;w=Math.floor(w/2);}
  return reversed;
}

function compatibleCensus(otherWords, demand, caps, report, opts={}) {
  const early=22,late=23,size=2**early,full=size-1,tail=2**late-1;
  const ban=numericTriple(),forward=new Uint8Array(size),backward=new Uint8Array(size);
  function fastReverse22(x) {return rev[x>>>11]|(rev[x&2047]<<11);}
  const rev=new Uint16Array(2048);
  for(let i=1;i<rev.length;i++)rev[i]=((i&1)<<10)|(rev[i>>>1]>>>1);
  for(const w of otherWords){
    const edge=fastReverse22(Math.floor(w/2**23));
    forward[full^ban(w)]=1;
    backward[edge]=1;
  }
  for(let b=1;b<size;b*=2)for(let q=0;q<size;q+=2*b)for(let j=q+b;j<q+2*b;j++){
    forward[j-b]|=forward[j];
    backward[j]|=backward[j-b];
  }
  const lbit=p=>p<early?1<<p:0,hbit=p=>p>=early?1<<(p-early):0;
  const crossing=Array.from({length:45},()=>[]),inside=Array.from({length:45},()=>[]);
  for(let j=0;j<22;j++)for(let d=1;(-1-j)+3*d<45;d++){
    const a=-1-j+d,b=a+d,c=b+d;
    if(a>=0)crossing[c].push([lbit(a)|lbit(b),hbit(a)|hbit(b),1<<j]);
  }
  for(let p=0;p<45;p++)for(let d=1;p-2*d>=0&&p+d<45;d++)
    inside[p].push([lbit(p-2*d)|lbit(p-d),hbit(p-2*d)|hbit(p-d),lbit(p+d),hbit(p+d)]);
  const stats={nodes:0,missing_forward:0,missing_reverse:0,capacity:0,emitted:0};
  const span=opts.span||45;
  function visit(l,h,ol,oh,x,y,taken) {
    stats.nodes++;
    if(!forward[l]){stats.missing_forward++;return;}
    if(!backward[full^taken]){stats.missing_reverse++;return;}
    if(x+y===demand){
      const r=fastReverse22(l)*2**23+2*fastReverse22(h&full)+(h>>>22);
      if(opts.checkBan&&ban(r)!==taken)throw Error('coordinate disagreement');
      stats.emitted++;report(r);return;
    }
    if(x+y+Math.min(caps[ol],caps[l|ol]-x)+Math.min(caps[oh],caps[h|oh]-y)<demand){
      stats.capacity++;return;
    }
    const lb=ol&-ol,hb=lb?0:oh&-oh,p=31-Math.clz32(lb||hb)+(lb?0:early);
    if(!(lb||hb))throw Error('empty pool');
    let a=ol^lb,b=oh^hb;
    visit(l,h,a,b,x,y,taken);
    for(const [ll,hh,bl,bh] of inside[p])if((l&ll)===ll&&(h&hh)===hh){a&=~bl;b&=~bh;}
    for(const [ll,hh,mask] of crossing[p])if((l&ll)===ll&&(h&hh)===hh)taken|=mask;
    visit(l|lb,h|hb,a,b,x+Number(Boolean(lb)),y+Number(Boolean(hb)),taken);
  }
  visit(0,0,full,span<=early?0:2**(span-early)-1,0,0,0);
  return stats;
}
function coupled(left,right,width=22) {
  const size=2**width,full=size-1,length=size>>>5;
  const masks=[0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff];
  function signals(bank,active) {
    const incoming=new Uint32Array(length),outgoing=new Uint32Array(length);
    for(const i of active) {
      const seed=bank.end[i]&full,free=full^(bank.ban[i]&full);
      incoming[seed>>>5]|=1<<(seed&31);outgoing[free>>>5]|=1<<(free&31);
    }
    for(let i=0;i<width;i++) {
      const step=2**i;
      if(i<5){
        for(let j=0;j<length;j++){
          incoming[j]|=(incoming[j]&masks[i])<<step;
          outgoing[j]|=(outgoing[j]&~masks[i])>>>step;
        }
      }else{
        const stride=step>>>5;
        for(let base=0;base<length;base+=2*stride)for(let j=base+stride;j<base+2*stride;j++){
          incoming[j]|=incoming[j-stride];outgoing[j-stride]|=outgoing[j];
        }
      }
    }
    return {incoming,outgoing};
  }
  function prune(bank,active,tests) {
    let n=0;
    for(const i of active){
      const free=full^(bank.ban[i]&full),edge=bank.end[i]&full;
      if(((tests.incoming[free>>>5]>>>(free&31))&1)&&((tests.outgoing[edge>>>5]>>>(edge&31))&1))active[n++]=i;
    }
    return active.subarray(0,n);
  }
  let a=Uint32Array.from({length:left.word.length},(_,i)=>i),b=Uint32Array.from({length:right.word.length},(_,i)=>i);
  const trace=[];
  while(a.length&&b.length){
    const p=signals(left,a),q=signals(right,b);
    const nextA=prune(left,a,q),nextB=prune(right,b,p);
    trace.push([nextA.length,nextB.length]);
    if(nextA.length===a.length&&nextB.length===b.length)break;
    a=nextA;b=nextB;
  }
  return {a,b,trace};
}
function boundaryBank(words) {
  const n=words.length, rev=new Uint16Array(2048),excluded=numericTriple();
  for(let i=1;i<2048;i++)rev[i]=((i&1)<<10)|(rev[i>>>1]>>>1);
  const ban=new Uint32Array(n),end=new Uint32Array(n);
  for(let i=0;i<n;i++){
    const w=words[i],top=Math.floor(w/2**23);
    ban[i]=excluded(w);end[i]=rev[top>>>11]|(rev[top&2047]<<11);
  }
  return {word:words,ban,end};
}
function crossCandidates(left,right,a,b,visit) {
  const n=2**22,full=n-1;
  const offsets=new Uint32Array(n+1);
  for(const j of b)offsets[right.end[j]+1]++;
  for(let i=0;i<n;i++)offsets[i+1]+=offsets[i];
  const cursor=offsets.slice(),byEdge=new Uint32Array(b.length);
  for(const j of b)byEdge[cursor[right.end[j]]++]=j;
  const head=new Int32Array(n).fill(-1),next=new Int32Array(left.word.length);
  for(const i of a){const available=full^left.ban[i];next[i]=head[available];head[available]=i;}
  let forward=0,both=0;
  for(let avail=0;avail<n;avail++)if(head[avail]>=0){
    let q=avail;
    while(true){
      for(let k=offsets[q];k<offsets[q+1];k++){
        const j=byEdge[k];
        for(let i=head[avail];i>=0;i=next[i]){
          forward++;
          if(!(left.end[i]&right.ban[j])){both++;visit(left.word[i],right.word[j]);}
        }
      }
      if(!q)break;
      q=(q-1)&avail;
    }
  }
  return {forward,both};
}
function mixedProjection(bank, selectedEnd, selectedBan) {
  const n=selectedEnd.length+selectedBan.length, size=2**n, full=size-1;
  function maps(sites, offset){
    const l=new Uint32Array(2048),h=new Uint32Array(2048);
    for(let word=0;word<2048;word++)for(let j=0;j<sites.length;j++){
      const p=sites[j];if(p<11)l[word]|=((word>>>p)&1)<< (offset+j);
      else h[word]|=((word>>>(p-11))&1)<< (offset+j);
    }
    return [l,h];
  }
  const [e0,e1]=maps(selectedEnd,0),[b0,b1]=maps(selectedBan,selectedEnd.length);
  function project(end,banned){return e0[end&2047]|e1[end>>>11]|b0[banned&2047]|b1[banned>>>11];}
  const up=new Uint32Array(size>>>5);
  let signatures=0;
  for(let i=0;i<bank.end.length;i++){const p=project(bank.end[i],bank.ban[i]);const b=1<<(p&31);if(!(up[p>>>5]&b))signatures++;up[p>>>5]|=b;}
  const masks=[0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff];
  for(let j=0;j<n;j++){
    const bit=1<<j;
    if(j<5){for(let t=0;t<up.length;t++)up[t]|=(up[t]&masks[j])<<bit;}
    else{const stride=bit>>>5;for(let z=0;z<up.length;z+=2*stride)for(let t=z+stride;t<z+2*stride;t++)up[t]|=up[t-stride];}
  }
  const passes=(end,ban)=>{const p=full^project(ban,end);return (up[p>>>5]>>>(p&31))&1;};
  return {passes,signatures,entries:size,sites:[selectedEnd,selectedBan]};
}
function orthogonalTree(bank) {
  const index=Uint32Array.from({length:bank.word.length},(_,i)=>i),nodes=[];
  function build(begin,stop){
    let commonE=(1<<22)-1,commonB=commonE,unionE=0,unionB=0;
    for(let p=begin;p<stop;p++){
      const i=index[p],e=bank.end[i],b=bank.ban[i];
      commonE&=e;commonB&=b;unionE|=e;unionB|=b;
    }
    const id=nodes.length;
    const node={begin,stop,commonE,commonB,unionE,unionB,left:-1,right:-1};
    nodes.push(node);
    if(stop-begin<=12||(!(unionE^commonE)&&!(unionB^commonB)))return id;
    const es=new Uint32Array(22),bs=new Uint32Array(22);
    for(let p=begin;p<stop;p++){
      const i=index[p];
      for(let e=bank.end[i]^commonE;e;e&=e-1)es[31-Math.clz32(e&-e)]++;
      for(let b=bank.ban[i]^commonB;b;b&=b-1)bs[31-Math.clz32(b&-b)]++;
    }
    const n=stop-begin;let best=0,rank=-1;
    for(let j=0;j<44;j++){
      const k=j<22?es[j]:bs[j-22],cost=Math.min(k,n-k);
      if(cost>rank){rank=cost;best=j;}
    }
    if(rank<=0)throw Error('no separating coordinate');
    const bit=1<<(best%22),column=best<22?bank.end:bank.ban;
    let low=begin,high=stop-1;
    while(low<=high){
      if(column[index[low]]&bit){const t=index[low];index[low]=index[high];index[high]=t;high--;}
      else low++;
    }
    node.left=build(begin,low);node.right=build(low,stop);
    return id;
  }
  build(0,index.length);
  const stats={queries:0,nodes:0,leafComparisons:0};
  function walk(id,end,ban,visit,first) {
    const z=nodes[id];stats.nodes++;
    if((z.commonE&ban)||(z.commonB&end))return false;
    if(z.left>=0){
      const a=walk(z.left,end,ban,visit,first);
      if(a&&first)return true;
      return walk(z.right,end,ban,visit,first)||a;
    }
    let on=false;
    for(let p=z.begin;p<z.stop;p++){
      const i=index[p];stats.leafComparisons++;
      if(!(bank.end[i]&ban)&&!(bank.ban[i]&end)){
        if(visit)visit(i);on=true;if(first)break;
      }
    }
    return on;
  }
  return {count:nodes.length,stats,query:(e,b,visit,first=false)=>{stats.queries++;return walk(0,e,b,visit,first);}};
}
const plan = JSON.parse(read('paired-22-20.json'));
const words = [];
physicalWords(22,w=>words.push(w));
assert.equal(words.length,plan.original_left_words);
const right = [];
const stats = compatibleCensus(words,20,exactCap23(),w=>right.push(w),{checkBan:true});
for (const k of Object.keys(stats)) assert.equal(stats[k],plan.forward_catalogue.stat[k]);
right.sort((a,b)=>a-b);
const leftBank=boundaryBank(words), rightBank=boundaryBank(right), active=coupled(leftBank,rightBank);
assert.deepEqual(active.trace,plan.coupled.trace);
const original=[];
const coverage=crossCandidates(leftBank,rightBank,active.a,active.b,(l,r)=>original.push([l,r]));
assert.equal(coverage.forward,plan.coupled.forward);
assert.equal(coverage.both,plan.coupled.both);
const order=(a,b)=>a[0]-b[0]||a[1]-b[1];
original.sort(order);

const tree=orthogonalTree(leftBank);
const filters=plan.mixed_projections.map(f=>mixedProjection(leftBank,...f.sites));
const independent=[];
for(let i=0;i<right.length;i++){
  if(filters.every(f=>f.passes(rightBank.end[i],rightBank.ban[i])))
    tree.query(rightBank.end[i],rightBank.ban[i],j=>independent.push([words[j],right[i]]));
}
independent.sort(order);
assert.deepEqual(independent,original);
const raw=read('paired-22-20.tsv');
assert.equal(digest(raw),plan.witnesses_sha256);
const certificates=raw.toString('ascii').trim().split('\n').map(l=>l.split(' ').map(Number));
assert.deepEqual(certificates.map(([l,r])=>[l,r]),original);
for(const [l,r,a,d] of certificates){
  assert(d>0 && a>=0 && a+d<45 && a+2*d>=45 && a+3*d<90);
  assert([0,1,2,3].every(k=>{
    const i=a+k*d;
    return i<45 ? Math.floor(l/2**i)%2===1 : Math.floor(r/2**(89-i))%2===1;
  }));
}
console.log(JSON.stringify({physical_candidates:stats.emitted,forward:coverage.forward,
  verified_pairs:coverage.both,independent_queries:tree.stats.queries,witness_digest:digest(raw)}));
