import {readFileSync} from 'node:fs';
import {primes,value,children,inspect,tryset,fit,pow,rng,PERIOD,HALF} from './phase-fit-search.mjs?period=10475665200';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const oldJoint=read('../combined-plus-four.json');
const old=[oldJoint.modulus,oldJoint.root,oldJoint.residue],pencils=read('./pencil17.json');
const input=read('./compatible-fit.json');
function previousPhase(r,m){let target=r.p-pow(m,r.p-2,r.p);if(pow(target,r.e,r.p)!==1)return -2;
const n=Math.ceil(Math.sqrt(r.e)),tab=new Map();let x=1;for(let j=0;j<n;j++,x=x*r.g%r.p)tab.set(x,j);
let w=pow(pow(r.g,n,r.p),r.p-2,r.p);for(let i=0;i<=n;i++,target=target*w%r.p)if(tab.has(target))return (i*n+tab.get(target))%r.e;throw Error('phase')}
function restoreRoots(rows,orig,ex){let M=BigInt(orig[0]),m=BigInt(orig[2]),fixed=new Map([[1481,601],[1777,882],...ex.map(r=>[r.p,r.m])]);for(let r of rows){let v=fixed.has(r.p)?fixed.get(r.p):M%BigInt(r.p)===0n?Number(m%BigInt(r.p)):null;r.locked=v!==null;r.phase=r.locked?previousPhase(r,v):-1}return rows}

function sampleOldLocked(R,n,seed){let rd=rng(seed),out=[],locked=tryset(R.filter(r=>r.locked&&HALF%r.e===0)),used=new Set();while(out.length<n){let k=rd(HALF),l=rd(HALF);if(locked(k,l))continue;let key=k+','+l;if(used.has(key))continue;used.add(key);out.push([k,l])}return out}
const R=restoreRoots(primes(input.searchLimit),old,pencils);
// The earlier explicit four-fifths extension introduces prime factors q not dividing T.
const p184=new Set(read('./four-fifths.json').map(r=>r[0]));
if(R.some(r=>p184.has(r.p)))throw Error('unexpected already-fixed prime');
let training=sampleOldLocked(R,130,842531),holdout=sampleOldLocked(R,12000,7342451);
const log=[];
for(let stage=0;stage<9;stage++){
  const outcome=fit(R,training.flatMap(v=>children(...v)),8,stage);
  const base=inspect(R,training),test=inspect(R,holdout);
  log.push({round:stage,training:training.length,fit:outcome,
            whole:base.whole,heldout:test.whole,heldoutChildren:test.childrenHit});
  const next=sampleOldLocked(R,2500,77421+stage*130027);
  const missing=inspect(R,next).firstMiss.slice(0,75);
  if(stage<8)training.push(...missing);
}
if(JSON.stringify(log)!==JSON.stringify(input.jointFitLog))throw Error('fit receipt');
const initial=new Map(input.initialNewPhases);
for(let r of R)if(!r.locked&&initial.get(r.p)!==r.phase)throw Error('initial phase');
function fixedPackets(R,count,seed){let old=R.filter(r=>HALF%r.e===0),fresh=R.filter(r=>HALF%r.e!==0),free=fresh.filter(r=>!r.locked),locked=fresh.filter(r=>r.locked);const priorHit=tryset(old),rand=rng(seed);let pts=[],seen=new Set();while(pts.length<count){let k=rand(HALF),l=rand(HALF);if(priorHit(k,l))continue;let key=k+','+l;if(!seen.has(key)){seen.add(key);pts.push([k,l])}}
const bits=r=>Array.from({length:4},(_,i)=>(((i>>1)*r.a+(i&1)*r.b)%2===0)?(1<<i):0).reduce((a,b)=>a+b);
let masks=new Uint8Array(count),codes=new Map(),pop=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];for(let r of fresh){let vs=Int32Array.from(pts,([k,l])=>value(r,k,l));codes.set(r.p,vs);r.bit=bits(r);if(r.locked)for(let i=0;i<count;i++){let v=vs[i];if(v===r.phase)masks[i]|=r.bit;else if((v+r.e/2)%r.e===r.phase)masks[i]|=15^r.bit}}
let initial=masks.filter(x=>x===15).length,out=[],unused=new Set(free);for(let stage=0;unused.size;stage++){let global=null;for(let r of unused){let W=new Float64Array(r.e),hit=codes.get(r.p);for(let i=0;i<count;i++){let cur=masks[i];if(cur===15)continue;let u=hit[i],v=(u+r.e/2)%r.e;if(r.restricted&&u%7!==0)continue;
for(let [c,b]of [[u,r.bit],[v,15^r.bit]]){let next=cur|b;if(next===cur)continue;W[c]+=(next===15?1000000:0)+pop[next]-pop[cur]}}
let best=0;for(let c=1;c<r.e;c++)if(W[c]>W[best])best=c;if(!global||W[best]>global.score)global={r,c:best,score:W[best]}}
let {r,c}=global;r.phase=c;unused.delete(r);let n=0,h=0,hit=codes.get(r.p);for(let i=0;i<count;i++){let v=hit[i],t=masks[i];if(v===c)masks[i]|=r.bit;else if((v+r.e/2)%r.e===c)masks[i]|=15^r.bit;if(t!==15&&masks[i]===15)n++;h+=pop[masks[i]]-pop[t]}out.push({p:r.p,c,completed:n,points:h})}
let total=masks.filter(x=>x===15).length,points=masks.reduce((s,c)=>s+pop[c],0);
return {initial,final:total,points,assign:out,remainingExamples:pts.filter((v,i)=>masks[i]!==15).slice(0,4)}}
const packet=fixedPackets(R,24000,13643911),final=new Map(input.new.map(z=>[z[0],z[4]]));
if(packet.initial!==input.initialFrozenFullyCovered||packet.final!==input.finalFrozenFullyCovered||packet.points!==input.frozenChildren)throw Error('frozen receipt');
for(let r of R)if(!r.locked&&final.get(r.p)!==r.phase)throw Error('frozen phase');
console.log(JSON.stringify({period:PERIOD,fit:log,frozen:packet},null,2));
