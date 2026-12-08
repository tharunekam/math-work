"use strict";
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const here=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),'utf8'));
const words=here('../symbolic-lower/word-intervals.json'),marks=here('fixed-evidence.json'),pool=here('variable-sources.json').pool;
const fixed=here('fixed-repeat-quadratic.json'),qs=here('fixed-repeat-quartic.json');
const library=fs.readFileSync(path.join(__dirname,'../../../replay-rank-six-33-tip-obstructions.cjs'),'utf8');
const [scalar,quad]=Function(library.slice(library.indexOf('function quadraticTrace'),library.indexOf('function cTipProfile'))+';return [tracePair,quadraticTrace]')();
const {fixedCharacter}=require('../../../fixed-primary-overlap/trace.cjs');
const {quarticPeriod}=require('../../../fixed-primary-overlap/quartic-period.cjs');
for(const r of [...fixed,...[0,12,24,36].flatMap(i=>here('quadratic-'+i+'.json'))]){
 assert.equal(r.gcd,'1');assert.deepEqual(fixedCharacter(r.discriminant,r.base,pool,scalar,quad),r)
}
for(const r of qs)for(const method of ['binary','window']){
 assert.equal(r.gcd,'1');assert.equal(r.nonzeroRootGcd,'1');assert.equal(r.denominatorGcd,'1');
 assert.deepEqual(quarticPeriod(r.ell,r.base,pool,method),r);
}
const products=new Set;
for(const row of words){
 let tips=[31n,223n,607n];
 for(const q of row.row.map(BigInt))tips=[...tips.filter(t=>(q+1n)%t!==0n),q];
 const subsets=[1n];for(const t of tips)subsets.push(...subsets.map(x=>x*t));
 subsets.forEach(d=>products.add(String(d)));
}
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n), gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
assert.equal(products.size,24053);
for(const [b,a,c,expected] of marks.residualTipGcds){
 const N=(BigInt(b)**64n+1n)/2n;let z=1n;
 for(const d of products)z=z*((N-2n*BigInt(d)-1n)%C)%C;
 assert.equal(String(z),expected);assert.equal(String(gcd(N-1n,C)),a);assert.equal(String(gcd(C,z)),c);assert.equal(a,'1');assert.equal(c,'1');
}
const residual=[...products].filter(s=>BigInt(s)%16n===1n&&!marks.blockedCompanionTips.some(([q])=>BigInt(s)%BigInt(q)===0n));
assert.deepEqual(residual,marks.companionTipSubsets);
const {companion}=require('./companion.cjs');
const receipts=here('smooth-companions.json');
for(const r of receipts){assert.deepEqual(companion(r.base,residual),r);assert.ok(r.results.every(z=>!z.hits.length))}
console.log('All 58 quadratic pairs, five quartic period pairs, 24,053 tip products and two smooth fixed companions verified.');
