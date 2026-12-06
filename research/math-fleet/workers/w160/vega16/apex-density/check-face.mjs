// Run with Node.js 20 or later. Input is the independently checked sharp certificate.
import fs from 'node:fs';
import assert from 'node:assert/strict';
const c=JSON.parse(fs.readFileSync(new URL('minimum-exact.json',import.meta.url),'utf8'));
function adjacent(i,j) {
  if (i>j) return adjacent(j,i);
  if (j<8) return 3<=j-i && j-i<=5;
  if (i<8) return [[8,11],[9,12],[10,13]][i<3?0:i<6?1:2].includes(j);
  const a=i-8,b=j-8;
  if (b<6) return b===a+1 || b-a===5;
  if (b===6) return [0,2,4].includes(a);
  return [1,3,5,6].includes(a);
}
function rank(rows){const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;let pivots=[],used=[];for(let r=0;r<rows.length;r++){let v=rows[r].map(BigInt);for(let[k,u]of pivots){let x=v[k];if(!x)continue;let a=u[k];v=v.map((q,i)=>a*q-x*u[i]);let g=v.reduce(gcd,0n);if(g>1n)v=v.map(q=>q/g)}let k=v.findIndex(z=>z!==0n);if(k<0)continue;pivots.push([k,v]);used.push(r)}return {rank:pivots.length,used}}
const u=c.upper,d=[-1,0,-1,-1,0,-1,0,0,0,0,1,0,0,1,1,1],V=u.map((_,i)=>i),S=[3,4,5,6,13,14];
const sum=a=>a.reduce((s,x)=>s+x,0),weighted=(m,v)=>sum(v.filter((_,i)=>m>>i&1));
const inner=(x,y)=>sum(V.flatMap(i=>V.map(j=>adjacent(i,j)?x[i]*y[j]:0)));
const masks=[];
for(let m=0;m<65536;m++){
 if(V.every(i=>!(m>>i&1)||V.every(j=>!(m>>j&1)||!adjacent(i,j))))masks.push(m);
}
assert.equal(masks.length,443);
const M=masks.filter(m=>V.every(i=>m>>i&1||!masks.includes(m|1<<i)));
assert.deepEqual(M,c.masks);
const tight=M.filter(m=>weighted(m,u)===12);
const affines=[V.map(()=>1),...V.filter(i=>!u[i]).map(i=>V.map(j=>+(i===j))),
 ...tight.map(m=>V.map(i=>m>>i&1))];
assert.equal(rank(affines).rank,15);
assert.equal(tight.length,16);
assert.ok(affines.every(r=>sum(r.map((v,i)=>v*d[i]))===0));
const box=[...M.map(m=>[12-weighted(m,u),weighted(m,d)]),...V.map(i=>[u[i],-d[i]])];
assert.ok(box.every(([a,b])=>a>=-b&&a>=2*b));
assert.ok(box.some(([a,b])=>b<0&&a===-b)&&box.some(([a,b])=>b>0&&a===2*b));
const halves=[S,V.filter(i=>!S.includes(i))].map(Z=>[u.map((x,i)=>Z.includes(i)?x:0),d.map((x,i)=>Z.includes(i)?x:0)]);
for(const [p,q] of halves)assert.deepEqual([sum(p),sum(q),inner(p,p),2*inner(p,q),inner(q,q)],[15,0,18,0,0]);
assert.deepEqual([inner(u,u),2*inner(u,d),inner(d,d)],[222,0,12]);
const X=[0,3,2,2,3,0,0,0,0,0,1,0,0,0,0,4],Y=u.map((x,i)=>x-X[i]);
assert.deepEqual([sum(X),sum(Y),inner(X,X)+inner(Y,Y)],[15,15,38]);
const maxDegree=Math.max(...[X,Y].flatMap(x=>V.map(i=>sum(V.filter(j=>adjacent(i,j)).map(j=>x[j])))));
assert.equal(maxDegree,10);
assert.ok(38*400+40*300+900<72*400); // common denominator 360000 at D=1/20
console.log(JSON.stringify({segment_active_independence_rows:tight.length,affine_rank:15,segment_parameter:[-1,2],
 segment_numerator:d,half:S,half_energy:'1/50',complement_energy:'1/50',segment_tv_radius:'1/25',
 center_numerators:X,center_total_paired_numerator:38,max_center_neighbor_numerator:10,
 center_tv_radius:'1/20',energy_exclusion:'37/150+1/336000',rounded_registered_halves:true},null,2));
