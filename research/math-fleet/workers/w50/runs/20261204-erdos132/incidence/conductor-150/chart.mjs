// Replay from the directory containing the three JSON inputs and a pinned W50 research run.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';

const root=process.argv[2];
if(!root)throw Error('pass the research run directory from math-work@38ccda57845c84b442c24c37e21d8f24ae71599a');
const inputs=JSON.parse(fs.readFileSync(new URL('./exponents.json',import.meta.url),'utf8'));
const sites=JSON.parse(fs.readFileSync(new URL('./two-core.json',import.meta.url),'utf8'))[0];
if(sites.M!==150 || sites.unresolved.length || sites.cases.length!==92 || sites.nodes!==194)throw Error('incomplete dyadic support');
function read(p,expect){
 const bytes=fs.readFileSync(p);
 if(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex')!==expect)throw Error('incorrect pinned input: '+p);
 return bytes.toString('utf8');
}
function adapt(s,before,after){
 if(!s.includes(before)||s.indexOf(before)!==s.lastIndexOf(before))throw Error('unexpected pinned source: '+before);
 return s.replace(before,after);
}
const library=path.join(root,'certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs');
read(library,'1c9fdbd6c7e2dc4fc325cda3a67630848d242b5d');
let src=read(path.join(root,'incidence/mixed-rotations/dyadic-complete-chart.mjs'),'666d439fe11bd53a2cd5f2058be2b980e168b26b');
src=adapt(src,"'../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs'",JSON.stringify(pathToFileURL(path.resolve(library)).href));
const location=src.indexOf('const cutoffs =');
if(location<0)throw Error('original driver missing');
src=src.slice(0,location);
src=adapt(src,'const b = mul(base, K.z(j)),','if (t && !selected.has(t+","+j)) continue;\n      const b = mul(base, K.z(j)),');
src=adapt(src,'const v = sub(one, mul(b, K.z(j)));','if(t && !selected.has(t+","+j)) continue;\n      const v = sub(one, mul(b, K.z(j)));');
const matches=inputs.sufficient.matches;
const phaseKeys=matches.flatMap(([j,k])=>[[j,k].join(','),[-j,(150-k)%150].join(',')]);
src+='const selected=new Set('+JSON.stringify(phaseKeys)+');\n';
src+='export {mixedNonreal,physicallyFilter,realSiteCensus,scanAnchoredCliques,certifyRealOrder,cyclotomic,summary};';
const {mixedNonreal,physicallyFilter,realSiteCensus,scanAnchoredCliques,certifyRealOrder,cyclotomic,summary}=await import('data:text/javascript;base64,'+Buffer.from(src).toString('base64'));
const powers=[...new Set(matches.map(x=>x[0]))], model=inputs.bounds.models[0];
const non=mixedNonreal(150,powers,cyclotomic);
const physical=physicallyFilter(150,non,cyclotomic,certifyRealOrder);
const real=realSiteCensus(150,powers,physical,cyclotomic,certifyRealOrder);
const cliques=scanAnchoredCliques(150,physical,real,cyclotomic,certifyRealOrder);
if(cliques.winners.length)throw Error('remaining one-rare subset');
const gcd=(a,b)=>b?gcd(b,a%b):a;
const orders={};
for(const z of physical.sites){const m=150/gcd(z.c,150);orders[m]=(orders[m]||0)+1;}
console.log(JSON.stringify({report:summary(model,non,physical,real,cliques),angleOrders:orders},null,2));
