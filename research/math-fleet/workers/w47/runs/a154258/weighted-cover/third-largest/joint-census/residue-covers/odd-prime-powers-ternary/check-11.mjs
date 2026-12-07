import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import * as arithmetic from './powers-arithmetic.mjs';
import {certifyEllipticPrime} from './AtkinMorain.mjs';
import {checkJointCore} from './eleven-core.mjs';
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
function smallPeriodColumn(p, d) {
 const phases=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]];
 assert(Number.isSafeInteger((p-1)**2+p-1));
 const f=[0,1];for(let i=2;i<6*d;i++)f.push((f[i-2]+f[i-1])%p);
 return phases.map(grid=>{
  const counts=new Uint32Array(p);let maximum=0,points=0;
  for(let u=0;u<2;u++) for(let v=0;v<2;v++) for (const [a,b] of grid) {
   const ys=Array.from({length:d},(_,j)=>f[(b+3*v)%6+6*j]**2%p);
   for(let i=0;i<d;i++) {
    const x=f[(a+3*u)%6+6*i];
    for(const y of ys) {
     const n=++counts[(x+y)%p];if(n>maximum)maximum=n;
    }
   }
   points+=d*d;
  }
  assert.equal(points,16*d*d);
  return maximum;
 });
}

function assemble(q,raw,core,hints,cert,proveSmall,api,strong,supplement=[]) {
 const idx=new Map([...supplement,...raw].map(r=>[[r.m??1,r.a,r.k].join('/'),r])), extra=new Map(), merged=[];
 const combine=(key,v)=>{const old=extra.get(key)??v;extra.set(key,old.map((x,i)=>BigInt(x)<BigInt(v[i])?x:v[i]));};
 for(let m=1;BigInt(q)**BigInt(m)<2n**42n;m++){
  const rows=raw.filter(z=>z.m===m);
  if(rows.length){
   const v=api.exactMixedLow(q,rows,{1:core[1]},40000,190,m);
   merged.push({m,parts:v.parts});
   for(const r of api.factorGroups(q,m,rows,hints,cert,351)) {
    const key=[m,r.a,r.k].join('/');
    if(r.T==='5346') {
     const D=1n<<80n,h=2673n,p=26731n,d=891n,up=(x,y)=>(x+y-1n)/y;
     assert(r.explicit.includes(String(p)));
     assert(48n*h*h/p>=2n*h);
     const generic=up(D*9n*2n*h,4n*h*h);
     const populations=smallPeriodColumn(Number(p),Number(d));
     assert.deepEqual(populations,[790,640]);
     combine(key,r.charge.map((x,side)=>String(BigInt(x)-generic+up(D*BigInt(populations[side]),16n*d*d))));
    } else if(verifiedCaps[r.T]) {
     const group=verifiedCaps[r.T],d=group.d, unit=1n<<80n;
     assert.equal(r.unknown.length,0);
     assert.equal(d,Number(r.T)/(r.k?6:2));
     assert.deepEqual(r.explicit,group.rows.map(z=>z[0]));
     const charge=[0n,0n],population=16n*BigInt(d)*BigInt(d);
     for(const [p,e,o] of group.rows){
      const v=residueHashBound(p,d,21);assert.deepEqual(v,[e,o]);
      for(const side of [0,1])charge[side]+=(unit*BigInt(v[side])+population-1n)/population;
     }
     combine(key,charge);
    } else combine(key,r.charge);
   }
  }
  for(const a of [1,2])for(let k=0;k<=64;k++){const key=[m,a,k].join('/'),z=String(strong(q,m,a,k,idx.get(key),proveSmall));combine(key,[z,z]);}
 }
 for(const a of [1,2]) for(const k of [0,1]) extra.set([1,a,k].join('/'),['0','0']);
 const old={fractions:[{num:'-1',den:'1'},{num:'-1',den:'1'}]};
 return api.combinePowers(q,[],[],old,merged,{1:core[1]},[],extra);
}


const input=read('eleven-input.json');
const small=arithmetic.certifyHints(input.prime_proofs);
const elliptic=new Set();
for(const [n,name] of Object.entries(input.new_chains)) {
  const row=read('elliptic-eleven/'+name);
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
assert.equal(c.M,39366);assert.equal(c.K,54);assert.equal(c.M%11,8);
for(const side of [0,1]) {
 const p=c.parities[side],j=joint[side];
 const scale=BigInt(c.M/c.K)**2n;
 assert.equal(BigInt(p.base),(BigInt(p.required)+1n)*scale-BigInt(p.outside));
 p.base=String(BigInt(j.guaranteed)*scale-121n*BigInt(p.outside));
 p.total=String(121n*BigInt(p.total));
}
const raw=readFileSync(new URL('deep-candidates/11.tsv',import.meta.url),'utf8').trim().split('\n').map(s=>{
 const [q,m,a,k,h,bound,attempts,checked,...candidates]=s.split(' ');
 assert.equal(q,'11');
 return {q:+q,m:+m,a:+a,k:+k,h,bound,attempts:+attempts,checked:+checked,candidates};
});
const supplemental=read('../one-odd-prime-ternary/finite/cutoffs-7-41.json').records.filter(r=>r.q===11&&(r.k===12||r.k===13));
assert.equal(supplemental.length,4);
let F0=0n,F1=1n;
for(let j=0;j<1000;j++)[F0,F1]=[F1,F0+F1];
assert(2n*F1-F0<2n**695n);
const sharp=process.argv.includes('--sharp');
const verifiedCaps=sharp?read('eleven-residue-caps.json'):{};
const result=assemble(11,raw,core,input.hints,prime,prime,arithmetic,twoPrimeGroup,supplemental);
assert.deepEqual(result,read(sharp?'eleven-sharp-results.json':'eleven-results.json'));
if(sharp){
 assert(10000n*BigInt(result.fractions[0].num)>165n*BigInt(result.fractions[0].den));
 assert(10000n*BigInt(result.fractions[1].num)>587n*BigInt(result.fractions[1].den));
}else{
 assert(1000000n*BigInt(result.fractions[0].num)>866n*BigInt(result.fractions[0].den));
 assert(100000n*BigInt(result.fractions[1].num)>4306n*BigInt(result.fractions[1].den));
}
console.log('q=11'+(sharp?' sharp':''),JSON.stringify(result.fractions));
