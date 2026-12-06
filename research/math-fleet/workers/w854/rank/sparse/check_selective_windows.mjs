import {readFileSync} from 'node:fs';

function restrictWindows(anchors,packet) {
 const max=590237761,cut=8191,targets=[1868322,5439831,13035617,30841311],words=new Uint32Array((max>>>6)+1);
 words.fill(0xffffffff);words[0]&=~1;const prime=[];
 for(let p=2;p<=cut;p++) {if(prime.some(d=>d*d<=p&&p%d===0))continue;prime.push(p);if(p===2)continue;for(let j=(p*p)>>1;j<=(max>>1);j+=p)words[j>>>5]&=~(1<<(j&31));}
 const ones=x=>{x-=x>>>1&1431655765;x=(x&858993459)+(x>>>2&858993459);return ((x+(x>>>4)&252645135)*16843009)>>>24};
 const short=new Uint16Array(words.length),long=new Uint32Array((words.length>>>10)+1);let rank=1;
 for(let w=0;w<words.length;w++){if(!(w&1023))long[w>>>10]=rank;short[w]=rank-long[w>>>10];rank+=ones(words[w]);}
 function rough(x){const i=(x-1)>>1,w=i>>>5,n=(i&31)+1;return long[w>>>10]+short[w]+ones(words[w]&(n===32?-1:(1<<n)-1));}
 const full=anchors.map(([x,r])=>[x,r,rough(x)]),cap=cut*cut,capRank=rough(cap);
 function run(points,bounds,capAt,record=false){
 const counts=[],ends=[],paths=[],spans=new Map();let boot=0;
 for(let k=16;k<=19;k++){let a=1,n=0;while(a<targets[k-16]&&n<850){let x=k*(a+1322164)-20868474,l=0,r=points.length;
 while(l<r){let t=(l+r)>>>1;if(points[t][0]<=x)l=t+1;else r=t;}
 const e=l?points[l-1]:null,h=points[l],small=capAt>=8192?rough(Math.min(x,capAt)):0;
 let floor=e?e[1]:0,tag='left',origin=e?e[0]:0;
 if(small>floor){floor=small;tag='bootstrap';origin=Math.min(x,capAt)}
 if(h){const range=(h[0]+1>>1)-(x+1>>1);if(range<=(bounds.get(h[0])||0)){
 const right=h[1]-h[2]+rough(x);if(right>floor){floor=right;tag='window';origin=h[0];}}}
 const b=Math.max(a,floor+1);n++;
 if(record){paths.push([k,a,x,b,tag,origin]);if(tag==='window')spans.set(origin,Math.max(spans.get(origin)||0,(origin+1>>1)-(x+1>>1)));if(tag==='bootstrap')boot=Math.max(boot,origin);}
 if(a===b)break;a=b;}counts.push(n);ends.push(a);}
 return {ok:ends.every((a,i)=>a>=targets[i]),steps:counts,ends,paths,bootstrap:boot,windows:Object.fromEntries(spans),oddIndices:(boot+1>>1)+[...spans.values()].reduce((s,v)=>s+v,0)};
 }
 const baseBounds=new Map(packet.windows.filter(w=>w.anchor!==null).map(w=>[w.anchor,w.hi-w.lo]));
 const baseCap=Math.max(...packet.windows[0].queries.map(q=>q[0]));
 const ref=run(full,baseBounds,baseCap,true);if(!ref.ok)throw Error('Restricted source trace failed');
 let best=null;const stats=[];
 for(const policy of ['largest-first','bootstrap-first','small-first','odd-even']){
 const b=new Map(baseBounds);let cutoff=baseCap;let order=[...b.keys(),0];
 const cost=z=>z?b.get(z):Math.floor((baseCap+1)/2);
 order.sort((x,y)=>policy==='bootstrap-first'&&(x===0||y===0)?(x===0?-1:1):policy==='small-first'?cost(x)-cost(y):policy==='odd-even'?(x%3-y%3||cost(y)-cost(x)):cost(y)-cost(x));
 for(const z of order){
 const size=z?b.get(z):cutoff;let lo=0,hi=size;
 while(lo<hi){let mid=Math.floor((lo+hi)/2);if(z)b.set(z,mid);else cutoff=mid;
 if(run(full,b,cutoff).ok)hi=mid;else lo=mid+1;}
 if(z)b.set(z,lo);else cutoff=lo;
 }
 const q=run(full,b,cutoff,true);if(!q.ok)throw Error('Nonmonotone result');
 const used=[...new Set(q.paths.filter(x=>x[4]!=='bootstrap').map(x=>x[5]))],out={policy,steps:q.steps,requestedCap:cutoff,usedAnchors:used.length,positiveWindows:Object.keys(q.windows).length,oddIndices:q.oddIndices,bootstrap:q.bootstrap};
 stats.push(out);if(!best||q.oddIndices<best.oddIndices)best={...out,anchors:anchors.filter(x=>used.includes(x[0])),allowed:Object.fromEntries(b),windows:q.windows,paths:q.paths};
 }return {reference:{steps:ref.steps,oddIndices:ref.oddIndices},stats,best};}

const read = file => JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
const packet = read('8191-relative-windows.json');
const expected = read('selective-relative-windows.json');
const observed = restrictWindows(packet.anchors,packet);
if(JSON.stringify(observed)!==JSON.stringify(expected))throw Error('Selective windows replay mismatch');
console.log(JSON.stringify(observed.stats));
