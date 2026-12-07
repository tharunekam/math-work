import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import * as arithmetic from './powers-arithmetic.mjs';
import {certifyEllipticPrime} from './AtkinMorain.mjs';

const read = f => JSON.parse(readFileSync(new URL(f, import.meta.url), 'utf8'));
const phaseSets=[[ [0,2],[2,0],[0,4],[4,0] ],[ [2,2],[2,4],[4,2],[4,4] ]];
let sheets=[0,1,2,3];
function phasesOf(parity) { return sheets.flatMap(q=>phaseSets[parity].map(([a,b])=>[(a+3*(q>>1))%6,(b+3*(q&1))%6])); }

function targetedCore(K,parity,ps,T,required,nodelimit=5000,timeout=60000){
  const phases=phasesOf(parity),N=phases.length*K*K,cols=[];
  for(const key of ps){
    const p=BigInt(key),F=[0n,1n];
    for(let i=2;i<6*K+6;i++)F.push((F[i-1]+F[i-2])%p);
    const labels=new Map(),C = new Uint32Array(N);let t=0,z=0;
    for(const [a,b] of phases) for(let i=0;i<K;i++)for(let j=0;j<K;j++){
      const v=(F[a+6*i]+F[b+6*j]*F[b+6*j])%p;let c=labels.get(v);
      if(c===undefined){c=t++;labels.set(v,c)} C[z++]=c;
    }
    cols.push({key,C,width:t});
  }
  let start=Date.now(),nodes=0,tight=0,branches=0,smallest=Infinity,deepest=0,delever=[];
  const active=cols.map((x,i)=>i),initial=Uint32Array.from({length:N},(_,i)=>i);
  function go(ids,alive,depth){
    if(++nodes>nodelimit||Date.now()-start>timeout)return null;
    deepest=Math.max(deepest,depth);
    const n=ids.length,lists=[],cand=[];if(n<=required)return false;let sum=0;
    for(const k of alive){const {C,width}=cols[k],freq=new Uint32Array(width);let cap=0;
      for(const idx of ids){const t=++freq[C[idx]];if(t>cap)cap=t}
      sum+=cap;lists.push({k,freq,cap});}
    const instant=n-sum;if(instant>required){smallest=Math.min(smallest,instant);return true;}
    if(!alive.length)return false;
    for(const item of lists){let dangerous=0;const minimum=item.cap+instant-required;for(const f of item.freq)if(f>=minimum&&f>0)dangerous++;
      const rank=minimum<=0?1e8+item.freq.length+(1-item.cap/n):dangerous+1/(1+item.cap);cand.push({item,dangerous,minimum,rank});}
    cand.sort((a,b)=>a.rank-b.rank);const {item,dangerous,minimum}=cand[0];
    const rest=alive.filter(k=>k!==item.k),C=cols[item.k].C, choices=[]; for(let c=0;c<item.freq.length;c++)if(item.freq[c]>0&&item.freq[c]>=minimum)choices.push(c);
    choices.sort((a,b)=>item.freq[b]-item.freq[a]);
    tight++;branches+=choices.length;if(depth===0)delever=[cols[item.k].key,instant,choices.length];
    for(const c of choices){const next=new Uint32Array(n-item.freq[c]);let j=0;for(const i of ids)if(C[i]!==c)next[j++]=i;const out=go(next,rest,depth+1);if(out!==true)return out;}
    return true;
  }
  const verdict=go(initial,active,0);return {K,parity,ps,required,verdict,nodes,tight,branches,smallest,deepest,root:delever,elapsed:Date.now()-start,N};
}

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
 for(let m=1;BigInt(q)**BigInt(m)<2n**42n;m++){
  const rows=raw.filter(z=>z.m===m);
  if(rows.length){
   const v=api.exactMixedLow(q,rows,{1:core[1]},40000,190,m);
   merged.push({m,parts:v.parts});
   for(const r of api.factorGroups(q,m,rows,hints,cert,351))combine([m,r.a,r.k].join('/'),r.charge);
  }
  for(const a of [1,2])for(let k=0;k<=64;k++){const key=[m,a,k].join('/'),z=String(strong(q,m,a,k,idx.get(key),proveSmall));combine(key,[z,z]);}
 }
 const old={fractions:[{num:'-1',den:'1'},{num:'-1',den:'1'}]};
 return api.combinePowers(q,[],[],old,merged,{1:core[1]},[],extra);
}

const input=read('thirteen-input.json');
const parent=read('elliptic-conductor-input.json');
const oldPock=arithmetic.certifyHints(parent.pock);
const deepPock=arithmetic.certifyHints(input.prime_proofs);
const elliptic=new Set();
for(const [table,terminals,directory] of [[parent.elliptic,parent.terminal,'elliptic-primes/'],[input.new_chains,input.terminal,'elliptic-thirteen/']]){
 const terminal=arithmetic.certifyHints(terminals);
 for(const [n,file] of Object.entries(table)){
  const row=read(directory+file);
  assert.equal(row.n,n);
  assert(certifyEllipticPrime(n,row.cert,terminal));
  elliptic.add(n);
 }
}
const prime=s=>deepPock(s)||oldPock(s)||elliptic.has(String(s));
const core=read('../one-odd-prime-ternary/mixed-cores.json');
const c=core[1], cfg=input.core;
assert.equal(c.M,cfg.M);assert.equal(c.K,cfg.K);
assert.deepEqual(cfg.ps,['17','19','53','109','2269','3079','4373','5779','19441','62650261']);
for(const side of [0,1]){
 const p=c.parities[side], cut=cfg.thresholds[side];
 const proof=targetedCore(c.K,side,cfg.ps,{},cut,5000,Infinity);
 assert.equal(proof.verdict,true);
 const periodRatio=BigInt(c.M/c.K);
 p.base=String(BigInt(p.base)+BigInt(cut-p.required)*periodRatio**2n);
 p.required=cut;
 console.log('generic core',side,cut,proof.nodes,p.base,p.total);
}
const raw=readFileSync(new URL('deep-candidates/13.tsv',import.meta.url),'utf8').trim().split('\n').map(s=>{
 const [q,m,a,k,h,bound,attempts,checked,...candidates]=s.split(' ');
 assert.equal(q,'13');
 return {q:+q,m:+m,a:+a,k:+k,h,bound,attempts:+attempts,checked:+checked,candidates};
});
const supplemental=read('../one-odd-prime-ternary/finite/cutoffs-7-41.json').records.filter(r=>r.q===13&&(r.k===12||r.k===13));
assert.equal(supplemental.length,4);
let F0=0n,F1=1n;
for(let j=0;j<1000;j++)[F0,F1]=[F1,F0+F1];
assert(2n*F1-F0<2n**695n);
const result=assemble(13,raw,core,input.hints,prime,prime,arithmetic,twoPrimeGroup,supplemental);
assert.deepEqual(result,read('thirteen-results.json'));
for(const f of result.fractions)assert(10000n*BigInt(f.num)>74n*BigInt(f.den));
console.log('q=13',JSON.stringify(result.fractions));
