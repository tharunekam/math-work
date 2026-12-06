import assert from 'node:assert/strict';
import {certifyEllipticPrime} from './AtkinMorain.mjs';
import {readFileSync,readdirSync} from 'node:fs';
import {exactMixedLow,certifyHints,factorGroups,combinePowers} from './powers-arithmetic.mjs';
const read=f=>JSON.parse(readFileSync(new URL(f,import.meta.url),'utf8'));
const list=d=>readdirSync(new URL(d,import.meta.url)).filter(f=>f.endsWith('.json')).sort();
const parent='../one-odd-prime-ternary/',core=read(parent+'mixed-cores.json'),base=read(parent+'summary.json').finite;
const linear=list(parent+'finite/').flatMap(s=>read(parent+'finite/'+s).records);
const allOld=list(parent+'exact-low/').flatMap(s=>read(parent+'exact-low/'+s));
const refined=list(parent+'refined/').map(s=>read(parent+'refined/'+s).proof);
const obs=read('forty-seven-results.json'),hints=read('primitive-factor-hints.json'),prime=certifyHints(read('recursive-prime-certificates.json'));
const folder=new URL('power-candidates/',import.meta.url), raw=readdirSync(folder).sort().flatMap(f=>readFileSync(new URL(f,folder),'utf8').trim().split('\n').map(s=>{const [q,m,a,k,h,bound,attempts,checked,...candidates]=s.split(' ');return {q:+q,m:+m,a:+a,k:+k,h,bound,attempts:+attempts,checked:+checked,candidates};}));
const qs=Object.keys(base).map(Number).filter(q=>q<211);assert.deepEqual(qs,obs.map(x=>x.q));
const archive=read('elliptic-conductor-input.json'),basePrime=certifyHints(archive.pock),terminal=certifyHints(archive.terminal),elliptic=new Set(),expected=read('seventeen-results.json');
for(const [n,file] of Object.entries(archive.elliptic)){const c=read('elliptic-primes/'+file);assert.equal(c.n,n);assert(certifyEllipticPrime(n,c.cert,terminal));elliptic.add(n);}
const cert=s=>basePrime(s)||elliptic.has(String(s));
const deepDir=new URL('deep-candidates/',import.meta.url),allDeep=readdirSync(deepDir).sort().flatMap(f=>readFileSync(new URL(f,deepDir),'utf8').trim().split('\n').map(s=>{const [q,m,a,k,h,bound,attempts,checked,...candidates]=s.split(' ');return {q:+q,m:+m,a:+a,k:+k,h,bound,attempts:+attempts,checked:+checked,candidates};}));
assert.equal(allDeep.length,2068);assert.equal(allDeep.reduce((n,r)=>n+r.attempts,0),155097932);assert.equal(allDeep.reduce((n,r)=>n+r.checked,0),33406871);assert.equal(allDeep.reduce((n,r)=>n+r.candidates.length,0),1212);
for(const gold of expected){const q=gold.q;if(process.argv[2]&&Number(process.argv[2])!==q)continue;
  const p=raw.filter(r=>r.q===q),t=linear.filter(r=>r.q===q),deep=allDeep.filter(r=>r.q===q),old=[...allOld,...refined].filter(v=>v.q===q),merged=[],extra=new Map();
  for(const m of [...new Set(deep.map(r=>r.m))]){
   const narrow=m===1?t:p.filter(r=>r.m===m),wide=deep.filter(r=>r.m===m),coreM=m===1?core:{1:core[1]};
   const no=narrow.length?exactMixedLow(q,narrow,coreM,60000,150,m).parts:null,yes=exactMixedLow(q,wide,coreM,40000,190,m).parts;
   merged.push({m,parts:yes.map((r,i)=>({a:r.a,k:r.k,charge:no?r.charge.map((x,b)=>BigInt(x)<BigInt(no[i].charge[b])?x:no[i].charge[b]):r.charge}))});
   const low=m<=6?[...factorGroups(q,m,narrow,archive.hints,basePrime,260),...factorGroups(q,m,narrow,archive.hints,cert,300)]:[],high=factorGroups(q,m,wide,archive.hints,cert,300);
   for(const r of [...low,...high]){const key=[m,r.a,r.k].join('/'),prior=extra.get(key)||r.charge;extra.set(key,prior.map((x,b)=>BigInt(x)<BigInt(r.charge[b])?x:r.charge[b]));}
  }
  const result=combinePowers(q,[],deep,base[q],merged,core,old,extra);assert.deepEqual(result,gold);for(const x of result.fractions)assert(10000n*BigInt(x.num)>65n*BigInt(x.den));
}
console.log('q=17,19,23 survive arbitrary exponents; all 25 ECPP chains and their terminal Pocklington witnesses are valid');
