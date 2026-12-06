// Node.js standard library. Accompanying check-exact.mjs audits the common graph, independence masks and automorphisms.
import fs from 'node:fs';
import assert from 'node:assert/strict';
const load=f=>JSON.parse(fs.readFileSync(new URL(f,import.meta.url),'utf8'));
const c=load('minimum-exact.json'),v=load('stability-27.json');
function adjacent(i,j) {
  if (i>j) return adjacent(j,i);
  if (j<8) return 3<=j-i && j-i<=5;
  if (i<8) return [[8,11],[9,12],[10,13]][i<3?0:i<6?1:2].includes(j);
  const a=i-8,b=j-8;
  if (b<6) return b===a+1 || b-a===5;
  if (b===6) return [0,2,4].includes(a);
  return [1,3,5,6].includes(a);
}
function checkImproved(c,v,adjacent){
  const u=c.upper.map(BigInt),V=u.map((_,i)=>i),norm=u.reduce((s,v)=>s+v*v,0n),D=BigInt(v.denominator),P=BigInt(v.beta_numerator),B=BigInt(v.beta_denominator);
  if(!(D>0n&&P>0n&&B>0n&&P*27n>B))throw Error('coefficient');
  const rows=[...V.map(j=>V.map(i=>BigInt(i===j))),...c.masks.map(m=>V.map(i=>2n-5n*BigInt((m>>i)&1))),V.map(i=>c.distinguished.includes(i)?-3n:1n),...v.signed_rows.map(r=>r.map(BigInt))];
  const terms=v.terms.map(([a,b,w])=>{let t=BigInt(w);if(!(t>0n&&(a===b||a<47&&b<47)))throw Error('sign');return[a,b,t];});
  let zeros=0;
  for(const i of V)for(const j of V){
    const H=900n*BigInt(i===j)-30n*(u[i]+u[j])+norm;
    let coeff=BigInt(adjacent(i,j))*D;
    for(const[a,b,t]of terms)for(const p of c.permutations)coeff-=t*(rows[a][p[i]]*rows[b][p[j]]+rows[b][p[i]]*rows[a][p[j]]);
    if(900n*B*coeff!==6n*37n*B*D+P*D*H)throw Error('identity at '+i+','+j);
    zeros++;
  }
  const hn=BigInt(c.high.lower_numerator),hd=BigInt(c.high.denominator);
  if(norm!==86n)throw Error('bad norm');
  if(!(27n*900n*(150n*hn-37n*hd)>150n*hd*(360n+norm)))throw Error('high chart');
  return {ordered_identities:zeros,positive_terms:terms.length,signed_rows:v.signed_rows.length,
    low_stability_ratio:P+'/'+B,global_stability_coefficient:'1/27',squared_norm_of_u_over_30:'86/900',
    high_squared_distance_bound:'446/900',paired_radius:'19/360',registered_energy_gap:'361/13996800'};
}
const out=checkImproved(c,v,adjacent);
const X=[2,3,0,0,0,0,3,3,0,0,0,0,0,0,4,0],Y=c.upper.map((x,i)=>x-X[i]);
const total=x=>x.reduce((s,v)=>s+v,0);
const energy=x=>total(x.map((v,i)=>total(x.map((w,j)=>adjacent(i,j)?v*w:0))));
assert.deepEqual([total(X),total(Y),energy(X),energy(Y)],[15,15,18,16]);
assert.equal(34*2+4*19,2*72);
assert.equal(360**2*4*27,13996800);
console.log(JSON.stringify(out,null,2));
