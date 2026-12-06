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
const extra43=read('additional-43.json');const q=43, p=raw.filter(v=>v.q===q),t=linear.filter(v=>v.q===q),old=[...allOld,...refined].filter(v=>v.q===q),list=[],extra=new Map(),parts=[],proven=certifyHints(extra43.certificates);
for(let m=1;m<=Math.max(...p.map(v=>v.m));m++){const candidates=m===1?t:p.filter(v=>v.m===m);list.push({m,parts:exactMixedLow(q,candidates,m===1?core:{1:core[1]},60000,150,m).parts});parts.push(...factorGroups(q,m,candidates,extra43.hints,proven,260));}
assert.deepEqual(parts,extra43.parts);for(const r of parts)extra.set([r.m,r.a,r.k].join('/'),r.charge);
const result=combinePowers(q,t,p,base[q],list,core,old,extra);assert.deepEqual(result,extra43.summary);
for(const r of result.fractions)assert(10000n*BigInt(r.num)>115n*BigInt(r.den));
console.log('q=43 verified on both input parities through all exponents');
