import { readFileSync } from 'node:fs';
import { primes, value, children, inspect, candidateTraining, tryset } from './phase-fit-search.mjs';

const load=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const original=load('./phase-fit-13967553600.json');
const packet=load('./phase-fit-packets.json');
const R=primes(original.primeLimit), T=original.period, B=T/2;
const assert=(v,s)=>{if(!v)throw Error(s)};
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const mod=(a,b)=>(a%b+b)%b;
function power(a,n,p){let v=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)v=v*a%p;return v}
function inv(a,p){let t=0,z=1,b=p;while(a){let n=Math.floor(b/a);[b,a]=[a,b-n*a];[t,z]=[z,t-n*z]}assert(b===1,'unit');return mod(t,p)}
function rootCRT(rows){let M=6n,X=1n;for(let r of rows){let e=r.p-1, exponent=mod(-r.I*r.phase,e);assert(e%7||exponent%7===0,'root class');let rootExp=e%7?mod(exponent*inv(7,e),e):exponent/7;
let x=mod(-power(r.primitive,rootExp,r.p),r.p),m=mod(-power(r.g,mod(-r.phase,r.e),r.p),r.p);
assert(power(x,7,r.p)===m&&power(2,r.e,r.p)===1&&power(3,r.e,r.p)===1,'actual root');
let p=BigInt(r.p),step=BigInt(mod((x-Number(X%p))*inv(Number(M%p),r.p),r.p));X+=M*step;M*=p;
assert(X%p===BigInt(x)&&X<M,'CRT');}
assert(gcd(X,6n)===1n&&X**7n>BigInt(Math.max(...rows.map(r=>r.p))),'properness');
return {rootDigits:String(X).length,modulusDigits:String(M).length}}
for(let i=0;i<R.length;i++){const [p,c]=original.phases[i];assert(R[i].p===p,'sorted phase');R[i].phase=c}
const base=inspect(R,original.training), ref=original.fit_log.at(-1);
assert(base.whole===original.training.length&&base.whole===ref.whole,'training receipt');
const locked=R.map(r=>({...r})),holdout=candidateTraining(locked,12000,7342451),measure=inspect(R,holdout);
assert(measure.whole===ref.heldout&&measure.childrenHit===ref.heldoutChildren,'holdout');
const initialCRT=rootCRT(R),byP=new Map(R.map(r=>[r.p,r]));
for(let [p,c]of packet.changes){let r=byP.get(p);assert(B%r.e!==0,'old fiber changed');r.phase=c}
const U=tryset(R.filter(r=>B%r.e===0)),full=tryset(R),witness=packet.uncoveredExamples[0];
let missing=children(...witness).filter(([k,l])=>!full(k,l));
assert(missing.length>0,'missing example');
for(let row of packet.packets){let a=byP.get(row.p1),b=byP.get(row.p2),[k,l]=row.anchor;
assert(!U(k,l)&&a.phase===row.c1&&b.phase===row.c2,'old-overlap check');
assert(value(a,k,l)===a.phase&&(value(b,k,l)+b.e/2)%b.e===b.phase,'opposite anchor phases');
assert(a.a%2===b.a%2&&a.b%2===b.b%2,'same parity form');
let g=[a.e*b.e,a.a*b.e,a.b*b.e,b.a*a.e,b.b*a.e,Math.abs(a.a*b.b-a.b*b.a)].reduce(gcd);
assert(a.e*b.e/(2*g)===row.index,'coset index');
for(let [K,L] of children(k,l))assert(Number(value(a,K,L)===a.phase)+Number(value(b,K,L)===b.phase)===1,'paired children')}
console.log(JSON.stringify({period:T,initialCRT,packetCRT:rootCRT(R),
  firstTrainingComplete:base.whole,firstHoldoutComplete:measure.whole,
  frozenOld: R.filter(r=>B%r.e===0).length,pairedCosets:packet.packets.length,
  missingChildren:missing,missesOnSeventhGrid:missing.filter(([k,l])=>k%7===0&&l%7===0).length},null,2));
