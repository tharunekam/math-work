import assert from 'node:assert/strict';
import {readFileSync,readdirSync} from 'node:fs';
import {mixedTrial,mixedFinite} from './small-prime-periods.mjs';
import {exactMixedLow} from './exact-primitive-periods.mjs';
import {uniformMixed} from './large-prime-bound.mjs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
const list=folder=>readdirSync(new URL(folder,import.meta.url)).filter(f=>f.endsWith('.json')).sort();
const cores=read('mixed-cores.json'),chosen=new Map(),raw=new Map(),expensive=process.argv.includes('--repeat-candidate-sieve');
function smaller(v){const [x,y]=v.fractions;return BigInt(x.num)*BigInt(y.den)<=BigInt(y.num)*BigInt(x.den)?x:y;}
function retain(q,src,result){
  const old=chosen.get(q),v=smaller(result);
  if(!old||BigInt(v.num)*BigInt(smaller(old.result).den)>BigInt(smaller(old.result).num)*BigInt(v.den))
    chosen.set(q,{method:src,result});
}
function eqPositive(raw,truth) {
  assert.deepEqual(raw,truth);
}
for(const file of list('finite/')){
 const packet=read('finite/'+file);assert.equal(packet.kmax,14);assert.equal(packet.trial_multiplier,1000);
 const byq=new Map();for(const row of packet.records){assert.equal(row.bound,String(BigInt(row.h)*1000n));if(!byq.has(row.q))byq.set(row.q,[]);byq.get(row.q).push(row);
   if(expensive)eqPositive(row,mixedTrial(row.q,row.a,row.k,1000));}
 for(const [q,rows] of byq){
  assert.equal(rows.length,30);assert.equal(new Set(rows.map(r=>r.a+':'+r.k)).size,30);assert(!raw.has(q));raw.set(q,rows);
  const r=mixedFinite(q,rows,cores),old=packet.results.find(v=>v.q===q);assert.deepEqual(r.fractions,old.fractions);retain(q,'primitive-count',r);
 }
}
for(const file of list('exact-low/')){
 for(const old of read('exact-low/'+file)){const proof=exactMixedLow(old.q,raw.get(old.q),cores,old.limit,old.window);
  assert.deepEqual(proof.parts,old.parts);assert.deepEqual(proof.result.fractions,old.result.fractions);retain(old.q,'exact-low',proof.result);}
}
for(const file of list('refined/')){
 const packet=read('refined/'+file),q=packet.q,old=packet.proof;
 assert.equal(packet.records.length,30);assert.equal(packet.multiplier,10000);
 for(const r of packet.records){if(expensive)eqPositive(r,mixedTrial(q,r.a,r.k,10000));}
 const proof=exactMixedLow(q,packet.records,cores,old.limit,old.window);assert.deepEqual(proof.parts,old.parts);assert.deepEqual(proof.result.fractions,old.result.fractions);retain(q,'tenfold-cutoff',proof.result);
}
const primes=[];for(let n=2;n<1100;n++)if(primes.every(p=>n%p))primes.push(n);
const expected=primes.filter(p=>p>=7);assert.deepEqual([...chosen.keys()].sort((a,b)=>a-b),expected);assert.equal(expected.length,181);
const result={};for(const q of expected){const {method,result:r}=chosen.get(q);for(const x of r.fractions)assert(BigInt(x.num)*10000n>59n*BigInt(x.den));result[q]={method,from:r.from,fractions:r.fractions};}
const large=uniformMixed();assert.deepEqual(large,read('large-prime-bound.json'));const den=BigInt(large.denominator),reg=30774088320338620953867n,high=BigInt(large.numerator);
const uniform=cores[1].parities.map(x=>({num:String(BigInt(x.base)*den-BigInt(x.total)*(reg+high)),den:String(BigInt(x.total)*den)}));
for(const x of uniform)assert(BigInt(x.num)*10000n>59n*BigInt(x.den));
const fingerprint=q=>result[q].fractions.reduce((a,b)=>BigInt(a.num)*BigInt(b.den)<=BigInt(b.num)*BigInt(a.den)?a:b);
const smallest=expected.reduce((q,r)=>BigInt(fingerprint(q).num)*BigInt(fingerprint(r).den)<=BigInt(fingerprint(r).num)*BigInt(fingerprint(q).den)?q:r);assert.equal(smallest,83);
console.log(JSON.stringify({finite_primes:181,minimum_q:83,minimum:fingerprint(83),all_large:uniform,finite:result},null,2));
