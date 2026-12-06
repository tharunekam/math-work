import { root } from '../../projective-grids/complete-three-fibers.mjs';
import { originalClasses } from '../../projective-grids/original-class-fields.mjs';
import { congruenceLines } from '../../projective-grids/balanced-pell-orbits.mjs';
import { genericCover } from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import { cycle,filterCycle,primesThrough } from '../cross-marked-fibers/modular-norm-cycles.mjs';
import { necessaryLines,periodLength,choosePrimes,modularUnit,markedOrbit } from './marked-norm-orbits.mjs';
import {pathToFileURL} from 'node:url';

const spec=[
  {T:62,abc:[427,759,35409105994],marked:4,empty:5,regular:'109256',
   known:['9','27312','109256','20394152369760']},
  {T:100,abc:[1111,1975,623949824086],marked:2,empty:3,regular:'284360',
   known:['9','71088','284360','359384989604448']}
];

function gcd(a,b){while(b){[a,b]=[b,a%b];} return a;}
function classLine(H,V,K){const g=gcd(H,V), m=(K/g)**2n;
  for(const [target,z] of congruenceLines((H*H-K*K)/(V*V),K)){
    if(target===m && (H/g-z*(V/g))%m===0n) return {m,z,g};
  }
  throw Error('Regular input missing its congruence line');
}
function emptyCycle(row,m,z,K,primeCap){
  const primes=primesThrough(primeCap);
  const data=cycle(row.D[0],Number(m),Number(z),K,primes);
  const result=filterCycle(data,{abc:row.X,squarefree:row.ds},primes,720720);
  if(result.some(v=>v.remaining!==0)) throw Error('An unmarked orbit survived');
  return {m:String(m),z:String(z),period:data.length,primeCap,
    anchors:result.map(r=>({index:r.index,steps:r.steps,remaining:r.remaining}))};
}

export function completeFiber(config){
  const {T,abc,marked,empty,regular,known}=config, K=abc[1]-abc[0];
  const rows=originalClasses(abc), mark=rows[marked], other=rows[empty];
  const emptyLines=congruenceLines(BigInt(other.D[0]),BigInt(K)).map(([m,z])=>emptyCycle(other,m,z,K,1100));
  const [a,b]=abc.map(BigInt), x=BigInt(regular), D=BigInt(mark.D[0]);
  const H=2n*a*b*x+a+b, V=root((H*H-BigInt(K)**2n)/D);
  if(H*H-D*V*V!==BigInt(K)**2n) throw Error('Incorrect marked norm representative');
  const coordinates=classLine(H,V,BigInt(K)), ramified=necessaryLines(abc,mark.ds,D,K);
  const orbitLines=ramified.lines.filter(({m,z})=>BigInt(m)===coordinates.m &&
    (BigInt(z)===coordinates.z || (BigInt(z)+coordinates.z)%coordinates.m===0n));
  if(orbitLines.length!==2) throw Error('Expected one conjugate pair of marked lines');
  const others=ramified.lines.filter(({m,z})=>!orbitLines.some(v=>v.m===m&&v.z===z));
  const otherLines=others.map(({m,z})=>emptyCycle(mark,m,z,K,500));
  const period=periodLength(D,150000000), primes=choosePrimes(D), unit=modularUnit(D,period,primes);
  // A continuant with two positive continued-fraction digits grows by at least a factor two.
  // This proves the positive marked representative lies below K times the fundamental unit.
  if(period<2*(H.toString(2).length+4)) throw Error('Need another representative normalization');
  const cutoff=markedOrbit(abc,mark.ds,mark.D,H,V,primes,unit);
  const classKey=r=>r.ds.join(',');
  const covered=new Set([classKey(mark),classKey(other)]), seen=new Set();
  const elementary=genericCover(abc,row=>{
    const key=classKey(row);
    if(!covered.has(key)) return undefined;
    seen.add(key);
    return {method:'covered in the accompanying congruence-line certificate'};
  });
  if(seen.size!==2) throw Error('Unexpected class routing');
  const points=[...elementary.marks.map(entry=>entry[0]),regular].map(BigInt).sort((u,v)=>u<v?-1:1);
  const values=points.map(t=>{
    const n=abc.reduce((v,c)=>v*(1n+BigInt(c)*t),1n), y=root(n);
    if(t<=0n || y*y!==n) throw Error('Point does not lie on the positive square fiber');
    return [String(t),String(y)];
  });
  if(values.map(v=>v[0]).join(',')!==known.join(',')) throw Error('Incorrect complete spectrum');
  return {T,abc,positive:values,elementary,emptyClass:{index:empty,ds:other.ds,lines:emptyLines},
    markedClass:{index:marked,ds:mark.ds,H:String(H),V:String(V),period,
    primeCount:primes.length,ramified,otherLines,cutoff}};
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const choice=process.argv[2]===undefined?spec:spec.filter(c=>c.T===Number(process.argv[2]));
  if(!choice.length) throw Error('Choose T=62 or 100');
  console.log(JSON.stringify(choice.map(completeFiber),null,2));
}
