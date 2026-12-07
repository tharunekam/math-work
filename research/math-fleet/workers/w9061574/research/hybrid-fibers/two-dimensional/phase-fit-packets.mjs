import {readFileSync} from 'node:fs';
import {primes,value,tryset,inspect} from './phase-fit-search.mjs';
const HALF=6983776800;
function numGcd(a,b){while(b)[a,b]=[b,a%b];return a}
function rng(seed){let state=seed>>>0;function next(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0}return n=>((next()%2048)*4294967296+next())%n}
function packets(R, count, seed){let F=R.filter(r=>HALF%r.e!==0), O=R.filter(r=>HALF%r.e===0);const hit=tryset(O), random=rng(seed),pts=[];let seen=new Set();for(let n=0;pts.length<count;n++){let k=random(HALF),l=random(HALF);if(hit(k,l))continue;let key=k+','+l;if(seen.has(key))continue;seen.add(key);pts.push([k,l])}
const values=F.map(r=>Int32Array.from(pts,([k,l])=>value(r,k,l))),dir=F.map(r=>r.b%2===0?2:r.a%2===0?0:1),gone=new Uint8Array(count),used=new Set(),assign=[],archive=[];
function pairIndex(a,b){let G=numGcd;return a.e*b.e/G(G(G(G(G(a.e*b.e,a.a*b.e),a.b*b.e),b.a*a.e),b.b*a.e),Math.abs(a.a*b.b-a.b*b.a))/2}
for(let step=0;step<Math.floor(F.length/2);step++){let best=null;
for(let i=0;i<F.length;i++)if(!used.has(i))for(let j=0;j<i;j++)if(!used.has(j)&&dir[i]===dir[j]){
let a=F[i],b=F[j],x=a.e/2,y=b.e/2,idx=pairIndex(a,b),hist=new Map(),v1=values[i],v2=values[j];
for(let z=0;z<count;z++){if(gone[z])continue;let u=v1[z],v=v2[z];if(a.restricted&&u%7||b.restricted&&v%7)continue;let code=2*((u%x)*y+v%y)+((u>=x)!==(v>=y));
let val=1+(hist.get(code)||0);hist.set(code,val);
if(!best||val>best.val||val===best.val&&idx<best.idx)best={i,j,z,val,idx,code}}
}
if(!best)break;let {i,j,z,code,idx}=best,a=F[i],b=F[j],x=a.e/2,y=b.e/2;
let c=values[i][z],d=(values[j][z]+y)%b.e;a.phase=c;b.phase=d;used.add(i);used.add(j);let touched=0;
for(let n=0;n<count;n++)if(!gone[n]){let u=values[i][n],v=values[j][n],key=2*((u%x)*y+v%y)+((u>=x)!==(v>=y));if(key===code){gone[n]=1;touched++}}
if(best.val!==touched)throw Error('histogram');
assign.push({p1:a.p,c1:c,p2:b.p,c2:d,anchor:pts[z],index:idx,gained:touched});archive.push([a.p,b.p])}
let check=inspect(R,pts);return {target:count,packets:assign,whole:check.whole,coveredChildren:check.childrenHit,uncoveredExamples:check.firstMiss.slice(0,5),changes:F.filter((r,i)=>used.has(i)).map(r=>[r.p,r.phase])}}
const old=JSON.parse(readFileSync(new URL('./phase-fit-13967553600.json',import.meta.url),'utf8'));
const R=primes(old.primeLimit);
for(let i=0;i<R.length;i++)R[i].phase=old.phases[i][1];
console.log(JSON.stringify(packets(R,32000,940293)));
