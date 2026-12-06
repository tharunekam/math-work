// Exact numerical preflight for the integer tables embedded in SharpDensity.lean.
// Run with Node.js from any working directory.
import fs from 'node:fs';
import assert from 'node:assert/strict';
const read=x=>fs.readFileSync(new URL(x,import.meta.url),'utf8');
const src=read('SharpDensity.lean');
const c=JSON.parse(read('minimum-exact.json'));
const stronger=JSON.parse(read('stability-27.json'));
function expand(c,s){
 const rs=c[s].signed_rows;const V=c.upper.map((_,i)=>i),set=new Set(c.distinguished),sgn=s==='low'?1:-1;
 const base=[...V.map(j=>V.map(i=>+(i===j))),...c.masks.map(m=>V.map(i=>2-5*(m>>i&1))),V.map(i=>sgn*(set.has(i)?-3:1))],ridx=new Map(base.map((v,i)=>[v.toString(),i])),pairs=new Map();
 for(const [a,b,k] of c[s].terms) for(const p of c.permutations){
   const arr=[a,b].map(t=>{const v=p.map(i=>(t<47?base[t]:rs[t-47])[i]);let id=ridx.get(v.toString());if(id===undefined){if(t<47)throw Error('lost permuted positivity form');id=base.length;base.push(v);ridx.set(v.toString(),id);}return id;});
   if(arr[0]>arr[1])arr.reverse();
   const ky=arr.join(',');pairs.set(ky,(pairs.get(ky)||0n)+BigInt(k));
 }
 return{rows:base.slice(47),terms:[...pairs.keys()].map(t=>[...t.split(',').map(Number),pairs.get(t).toString()])};
}
function linesAfter(key){ const start=src.indexOf(key); assert.ok(start>=0);const sub=src.slice(start);return sub.slice(sub.indexOf('#[\n')+3,sub.indexOf('\n]')).trim().split('\n').map(x=>x.trim().replace(/,$/,''));}
for(const s of ['low','high']){
 const expected=expand(c,s);
 assert.deepEqual(linesAfter('private def '+s+'Rows').map(x=>JSON.parse(x.slice(1))),expected.rows);
 assert.deepEqual(linesAfter('private def '+s+'Terms').map(x=>{const [a,b,v]=x.slice(1,-1).split(',');return [+a,+b,v];}),expected.terms);
 assert.ok(src.includes(c[s].denominator)&&src.includes(c[s].lower_numerator));
}
assert.deepEqual(JSON.parse(src.match(/private def masks[^\n]*:= #([^\n]+)/)[1]),c.masks);
assert.deepEqual(JSON.parse(src.match(/def numerator[^\n]*:= \(#(\[[^\]]+\])/)[1]),c.upper);
const low=expand(c,'low'),terms=low.terms,
 pick=JSON.parse(src.match(/private def chosen \(k[^\n]*?⟨\(#(\[[^\]]+\])/)[1]),
 mult=linesAfter('private def combinations').map(x=>JSON.parse(x.slice(1)).map(BigInt));
assert.equal(pick.length,15);assert.equal(mult.length,16);
let checks=0;
for(let j=0;j<16;j++)for(let i=0;i<16;i++){
 const value=pick.reduce((sum,t,k)=>{ const [a,b,v]=terms[Math.floor(t/2)];assert.ok(v!=='0'&&a===b&&a>=47);
 return sum+mult[j][k]*BigInt(low.rows[a-47][i]);},0n);
 assert.equal(value,1197468n*(30n*BigInt(i===j)-BigInt(c.upper[j])));checks++;
}
for(const needle of ['1197468 * ((if i=j then (30 : Int) else 0)','0 ≤ evalRow w false 46',
 'then -guardCoeff z else guardCoeff z','[8,9,11,12]','[4,5,6,14]','≤ 12',' = 222','(37 : ℝ)/150 < energy w'])assert.ok(src.includes(needle));
const extra=expand({...c,low:stronger},'low');
assert.deepEqual(linesAfter('private def strongerRows').map(x=>JSON.parse(x.slice(1))),extra.rows);
assert.deepEqual(linesAfter('private def strongerTerms').map(x=>{const [a,b,t]=x.slice(1,-1).split(',');return [+a,+b,t];}),extra.terms);
const D=BigInt(stronger.denominator),B=BigInt(stronger.beta_denominator),P=BigInt(stronger.beta_numerator),lo=37n*D/150n;
for(const val of [900n*B*D,900n*B*lo,D*P,900n*B,D,lo])assert.ok(src.includes(String(val)));
console.log(JSON.stringify({stability_terms:extra.terms.length,stability_signed_rows:extra.rows.length,low_terms:low.terms.length,high_terms:expand(c,'high').terms.length,rank_rows:pick.length,coordinate_identities:checks,theorems:['minimum_bound','attaining_weights','extremal_admissible','extremal_energy','strict_independence_bound','stability_27'],lean_elaboration:'pending'},null,2));
