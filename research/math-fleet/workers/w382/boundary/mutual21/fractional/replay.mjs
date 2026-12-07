import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const original=read('../../crossing-residuals21.tsv');
assert.equal(createHash('sha256').update(original).digest('hex'),'881b2d36935980e53d4a015059e9dc40f62dce56042ee558a091d43b5ca34e7a');
const rows=original.trim().split(/\r?\n/).map(line=>line.split(/\s+/).slice(0,2).map(BigInt));
const cert=JSON.parse(read('optimal.json'));
const progressions=[];
for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++)progressions.push([a,d]);
const crosses=([a,d])=>a+d<45&&a+2*d>=45;
const code=([a,d])=>a*32+d;
const columns=progressions.filter(crosses).map(code);
assert.equal(columns.length,337);
const payments=new Map(),charges=new Map(),spent=new Map(columns.map(c=>[c,0n]));
const primalDen=BigInt(cert.primal.denominator),dualDen=BigInt(cert.dual.denominator);
for(const [a,d,amount] of cert.primal.weights){
 const k=code([a,d]),n=BigInt(amount);assert.ok(columns.includes(k)&&!payments.has(k)&&n>0n);payments.set(k,n);
}
for(const [i,l,r,amount] of cert.dual.weights){
 assert.deepEqual(rows[i],[BigInt(l),BigInt(r)]);const n=BigInt(amount);assert.ok(n>0n&&!charges.has(i));charges.set(i,n);
}
for(const [i,[l,r]]of rows.entries()){
 const sites=Array.from({length:90},(_,j)=>j<45?Number(l>>BigInt(j)&1n):Number(r>>BigInt(89-j)&1n));
 assert.equal(sites.slice(0,45).reduce((a,b)=>a+b),21);assert.equal(sites.slice(45).reduce((a,b)=>a+b),21);
 let payment=0n;const charge=charges.get(i)??0n;
 for(const [a,d] of progressions){
   if(!(sites[a]&&sites[a+d]&&sites[a+2*d]&&sites[a+3*d]))continue;
   assert.ok(crosses([a,d]));const c=code([a,d]);payment+=payments.get(c)??0n;spent.set(c,spent.get(c)+charge);
 }
 assert.ok(payment>=primalDen);
}
for(const used of spent.values())assert.ok(used<=dualDen);
const sum=x=>[...x].reduce((a,b)=>a+b,0n);
const p=sum(payments.values()),d=sum(charges.values()),n=BigInt(cert.optimal_cost.numerator),q=BigInt(cert.optimal_cost.denominator);
assert.equal(p*q,primalDen*n);assert.equal(d*q,dualDen*n);assert.equal((n+q-1n)/q,26n);
assert.equal(rows.length,4433);assert.equal(payments.size,152);assert.equal(charges.size,153);
console.log(JSON.stringify({rows:rows.length,columns:337,primal_entries:payments.size,dual_entries:charges.size,optimal_cost:cert.optimal_cost,integer_lower:26}));
