import assert from 'node:assert/strict';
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
for(const rec of obs){const {q}=rec;if(process.argv[2]&&Number(process.argv[2])!==q)continue;
 const p=raw.filter(r=>r.q===q),t=linear.filter(r=>r.q===q),old=[...allOld,...refined].filter(r=>r.q===q), list=[],extra=new Map();
 for(let m=1;m<=Math.max(...p.map(r=>r.m));m++){const candidates=m===1?t:p.filter(r=>r.m===m);list.push({m,parts:exactMixedLow(q,candidates,m===1?core:{1:core[1]},60000,150,m).parts});
  if(m<=4)for(const r of factorGroups(q,m,candidates,hints,prime,210))extra.set([m,r.a,r.k].join('/'),r.charge);
 }
 const value=combinePowers(q,t,p,base[q],list,core,old,extra);assert.deepEqual(value,rec);
 if(q===41||q>=47)for(const r of value.fractions)assert(1000n*BigInt(r.num)>21n*BigInt(r.den));
}
console.log('passed exact higher-power conductor calculations',process.argv[2]||'all 43 smaller prime candidates');
