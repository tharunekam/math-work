import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import * as arithmetic from './powers-arithmetic.mjs';
import {certifyEllipticPrime} from './AtkinMorain.mjs';
import {checkJointCore} from './seven-core.mjs';
import {residueHashBound} from './ResidueHash.mjs';
const read = f=>JSON.parse(readFileSync(new URL(f,import.meta.url),'utf8'));

function twoPrimeGroup(q,m,a,k,r,proven){
 const D=1n<<80n,up=(v,d)=>(v+d-1n)/d,Q=BigInt(q),A=BigInt(a),h=A*Q**BigInt(m)*3n**BigInt(k),wa=k?9n:1n,wb=k?4n:1n;
 const log8=x=>BigInt((x**8n).toString(2).length-1);
 const e=(a===1?h:h/2n)*(k?2n:1n)*(Q-1n)/((k?3n:1n)*Q);
 const upper8=8000n+8n*695n*e;
 function root(v){let x=0n,y=1n;while(y*y*y<=v)y*=2n;while(x+1n<y){const z=(x+y)/2n;if(z**3n<=v)x=z;else y=z;}return x;}
 const c=root(864n*A*A*h*h);
 const load=p=>{let z=48n*h*h/p;z=c>z?c:z;return z<2n*h?z:2n*h;};
 if(r){let provenLog=0n,known=0n;const L=BigInt(r.bound);for(const s of r.candidates){const p=BigInt(s);
  known+=up(D*wa*load(p),wb*h*h);if(proven(s))provenLog+=1000n*log8(p);}
  const N=(upper8-provenLog)/(1000n*log8(L+1n));if(N<0n)throw Error('prime product limit');
  return up(D*wa*N*load(L),wb*h*h)+known;
 }
 const N=upper8/(1000n*log8(h-1n)),harm=10n+7n*BigInt(N.toString(2).length);
 return up(D*wa*N*c,wb*h*h)+up(D*wa*48n*(3n*h-1n)*harm,wb*2n*h*(h-1n)*10n);
}
function assemble(q,raw,core,hints,cert,proveSmall,api,strong,supplement=[]) {
 const idx=new Map([...supplement,...raw].map(r=>[[r.m??1,r.a,r.k].join('/'),r])), extra=new Map(), merged=[];
 const combine=(key,v)=>{const old=extra.get(key)??v;extra.set(key,old.map((x,i)=>BigInt(x)<BigInt(v[i])?x:v[i]));};
 for(let m=1;m<=3;m++){
  const rows=raw.filter(z=>z.m===m);
  if(rows.length){
   const v=api.exactMixedLow(q,rows,{1:core[1]},40000,190,m);
   merged.push({m,parts:v.parts});
   for(const r of api.factorGroups(q,m,rows,hints,cert,351)) {
    const key=[m,r.a,r.k].join('/'), selected=verifiedCaps[r.T];
    if(!selected) {combine(key,r.charge);continue;}
    if(r.unknown.length!==0) throw Error('selected period has unresolved cofactor');
    const d=selected.d, U=1n<<80n, ceil=(n,t)=>(n+t-1n)/t;
    assert.equal(d,Number(r.T)/(r.k?6:2));
    assert.deepEqual(r.explicit,[...selected.rows].map(z=>z[0]));
    const charge=[0n,0n];
    for(const [p,e,o] of selected.rows){
     const actual=residueHashBound(p,d,21);
     assert.deepEqual(actual,[e,o]);
     for(const side of [0,1])charge[side]+=ceil(U*BigInt(actual[side]),16n*BigInt(d*d));
    }
    combine(key,charge);
   }
  }
  for(const a of [1,2])for(let k=0;k<=64;k++){const key=[m,a,k].join('/'),z=String(strong(q,m,a,k,idx.get(key),proveSmall));combine(key,[z,z]);}
 }
 for(const a of [1,2]) for(const k of [0,1]) extra.set([1,a,k].join('/'),['0','0']);
 const old={fractions:[{num:'-1',den:'1'},{num:'-1',den:'1'}]};
 return api.combinePowers(q,[],[],old,merged,{1:core[1]},[],extra);
}


const input=read('seven-input.json');
const small=arithmetic.certifyHints(input.prime_proofs);
const elliptic=new Set();
for(const [n,name] of Object.entries(input.new_chains)) {
  const row=read('elliptic-seven/'+name);
  assert.equal(row.n,n);
  assert(certifyEllipticPrime(n,row.cert,small));
  elliptic.add(n);
}
const direct=new Map();
function prime(s) {
  s=String(s);
  if(small(s)||elliptic.has(s)) return true;
  if(!direct.has(s)) {
    const n=Number(s);let ok=n>=2&&n<=1000000000;
    if(ok) for(let j=2;j*j<=n;j++) if(n%j===0) {ok=false;break;}
    direct.set(s,ok);
  }
  return direct.get(s);
}
const core=read('../one-odd-prime-ternary/mixed-cores.json');
const joint=checkJointCore();
const c=core[1];
assert.equal(c.M,39366);assert.equal(c.K,54);assert.equal(c.M%7,5);
for(const side of [0,1]) {
 const p=c.parities[side],j=joint[side];
 const scale=BigInt(c.M/c.K)**2n;
 assert.equal(BigInt(p.base),(BigInt(p.required)+1n)*scale-BigInt(p.outside));
 p.base=String(BigInt(j.guaranteed)*scale-49n*BigInt(p.outside));
 p.total=String(49n*BigInt(p.total));
}
const raw=readFileSync(new URL('deep-candidates/7.tsv',import.meta.url),'utf8').trim().split('\n').map(s=>{
 const [q,m,a,k,h,bound,attempts,checked,...candidates]=s.split(' ');
 assert.equal(q,'7');
 return {q:+q,m:+m,a:+a,k:+k,h,bound,attempts:+attempts,checked:+checked,candidates};
});
const supplemental=read('../one-odd-prime-ternary/finite/cutoffs-7-41.json').records.filter(r=>r.q===7&&(r.k===12||r.k===13));
assert.equal(supplemental.length,4);
let F0=0n,F1=1n;
for(let j=0;j<1000;j++)[F0,F1]=[F1,F0+F1];
assert(2n*F1-F0<2n**695n);
const verifiedCaps=read('seven-residue-caps.json');
const result=assemble(7,raw,core,input.hints,prime,prime,arithmetic,twoPrimeGroup,supplemental);
const D=1n<<80n;
const bounded=result.linear.map((p,side)=>{
 let n=BigInt(p.num);const den=BigInt(p.den);
 for(const row of result.rows.filter(r=>r[0]===2||r[0]===3))
  n-=den/D*BigInt(row[side+1]);
 return {num:String(n),den:String(den)};
});
const conclusion={q:7,maximum_7_exponent:3,linear:result.linear,rows:result.rows.slice(0,3),bounded};
assert.deepEqual(conclusion,read('seven-cubic-results.json'));
assert(100000n*BigInt(bounded[0].num)>3539n*BigInt(bounded[0].den));
assert(100000n*BigInt(bounded[1].num)>6527n*BigInt(bounded[1].den));
console.log('q=7, A≤3',JSON.stringify(bounded));

export {core as readCore, raw as sieveRows, supplemental, prime as certifiedPrime, verifiedCaps, twoPrimeGroup as groupedUpperBound};
export const hints=input.hints;
