import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const bytes=readFileSync(process.argv[2]??'seven-joins-three-seeds.json'),witness=JSON.parse(bytes);
const rows=['010000','000010','211222','001000','100000','011111','000000','000100','000001'];
const phases=[2,2,0,2,0,1,0,0,1];
const triples='018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470'.split(' ');
const digits=x=>x.toString(3).padStart(7,'0').split('').map(Number);
const combine=(x,y,sign)=>parseInt(digits(x).map((a,i)=>(a+sign*digits(y)[i]+3)%3).join(''),3);
const negate=x=>combine(0,x,-1), axis=(x,y)=>{const d=combine(x,y,-1);return Math.min(d,negate(d));};
const sum=(x,y,z)=>combine(combine(x,y,1),z,1);
const native=new Map([[1,0]]);
for(const mark of triples){
 const points=[...mark].map((i,j)=>3*parseInt(rows[i],3)+(phases[i]+Number(j===2))%3),t=sum(...points);
 for(let j=0;j<3;j++){const d=axis(points[j],points[(j+1)%3]);assert(!native.has(d));native.set(d,t);}
}
assert.equal(native.size,109);
function withOrbit(d,t){
 const out=new Map(native);for(const z of [d,combine(d,t,1),combine(d,t,-1)]){
  const a=Math.min(z,negate(z));assert.equal(out.get(a)??t,t);out.set(a,t);
 }return out;
}
function replay(seed,steps,signs){
 const s=new Set(seed);assert.equal(s.size,seed.length);
 for(const [x,y,d,t,z] of steps){
  assert(s.has(x)&&s.has(y)&&x!==y);assert(!s.has(z));assert.equal(d,axis(x,y));
  assert.equal(signs.get(d),t);assert.equal(sum(x,y,z),t);s.add(z);
 }return s;
}
const fixed765=withOrbit(765,237),fixed247=withOrbit(247,29);
const A=replay(witness['926'].seed,witness['926'].steps,native);
const B=replay(witness['1341'].seed,witness['1341'].steps,native);
const a=[...A],b=[...B];
for(const [set,x,y,z]of [[A,88,730,1618],[A,0,1618,515],[B,89,731,1619],[B,0,1619,491]]){
 assert(set.has(x)&&set.has(y)&&!set.has(z));assert.equal(fixed765.get(axis(x,y)),sum(x,y,z));set.add(z);
}
const bOver=replay([...witness['1341'].seed,249],witness['1341'].with249_steps,native);assert.equal(bOver.size,28);
const common=[4,251,515].map(x=>[x,combine(249,x,1)]);
for(const [x,y]of common){assert(A.has(x));assert(B.has(y));}
assert(A.has(0));assert.equal(combine(249,0,1),249);
assert.equal(axis(common[0][1],common[1][1]),247);assert.equal(sum(...common.map(pair=>pair[1])),29);
const cOver=replay(witness['19'].seed,witness['19'].steps,fixed247);assert.equal(cOver.size,28);
const pre=[...witness['19'].steps,...witness['926'].steps,...witness['1341'].steps,...witness['1341'].with249_steps].filter(([, ,d,t])=>native.get(d)===t).map(([, ,d,t])=>d*2187+t);
for(const [d,t]of [[931,2098],[932,2049]]){assert.equal(native.get(d),t);pre.push(d*2187+t);}
const labels=[...new Set(pre)].sort((a,b)=>a-b).map(k=>[Math.floor(k/2187),k%2187]);
assert.equal(labels.length,31);
console.log(JSON.stringify({status:'passed',source_sha256:createHash('sha256').update(bytes).digest('hex'),original_signed_subsystem:labels,seeds:[witness['19'].seed,witness['926'].seed,witness['1341'].seed],natives_derived_in_two_smaller_planes:[a,b],common,joins_capacity:[witness['19'].steps.length,witness['1341'].with249_steps.length],joins_seed_and_shared_line:[4,4],hypothesis:'D(765)=237',forced:'D(247)=29',opposing_seed_19_capacity:cOver.size,opposing_seed_1341_capacity:bOver.size}));
