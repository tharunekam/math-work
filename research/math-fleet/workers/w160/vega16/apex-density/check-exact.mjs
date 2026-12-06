// Node.js, no installed packages. All certificate arithmetic is integral.
import fs from 'node:fs';
import assert from 'node:assert/strict';
const data=JSON.parse(fs.readFileSync(new URL('minimum-exact.json',import.meta.url),'utf8'));

function adjacent(i,j) {
  if (i>j) return adjacent(j,i);
  if (j<8) return 3<=j-i && j-i<=5;
  if (i<8) return [[8,11],[9,12],[10,13]][i<3?0:i<6?1:2].includes(j);
  const a=i-8,b=j-8;
  if (b<6) return b===a+1 || b-a===5;
  if (b===6) return [0,2,4].includes(a);
  return [1,3,5,6].includes(a);
}
function gcd(a,b) {
  if(a<0n) a=-a;
  if(b<0n) b=-b;
  while(b) [a,b]=[b,a%b];
  return a;
}
function rank(rows) {
  const pivot=[];
  for(const input of rows){
    let r=input.slice();
    for(const [k,p] of pivot) {
      const a=r[k], b=p[k];
      if(!a) continue;
      r=r.map((x,i)=>b*x-a*p[i]);
      const d=r.reduce(gcd,0n);
      if(d>1n) r=r.map(x=>x/d);
    }
    const k=r.findIndex(x=>x!==0n);
    if(k>=0) pivot.push([k,r]);
  }
  return pivot.length;
}
const V=Array.from({length:16},(_,i)=>i);
const total=a=>a.reduce((s,v)=>s+v,0n);
const ip=(a,b)=>total(a.map((v,i)=>v*b[i]));
const w=data.upper.map(BigInt);
assert.ok(w.length===16 && w.every(x=>x>=0n));
const mass=total(w);
const edges=V.flatMap(i=>V.filter(j=>i<j&&adjacent(i,j)).map(j=>[i,j]));
assert.equal(edges.length,41);
const e=2n*total(edges.map(([i,j])=>w[i]*w[j]));
assert.equal(e*150n,37n*mass*mass);
let independent=0, maximum=0n;
const isIndependent=m=>!edges.some(([i,j])=>(m>>i&1)&&(m>>j&1));
for(let m=0;m<65536;m++) if(isIndependent(m)){
  independent++;
  const s=total(w.filter((_,i)=>!!(m>>i&1)));
  if(s>maximum) maximum=s;
}
assert.equal(independent,443);
assert.ok(5n*maximum<=2n*mass);
assert.deepEqual(data.distinguished,[8,9,11,12]);
assert.deepEqual(data.threshold,[1,4]);
assert.equal(data.permutations.length,4);
for(const p of data.permutations) {
  assert.deepEqual(p.slice().sort((a,b)=>a-b),V);
  for(const i of V) for(const j of V) assert.equal(adjacent(p[i],p[j]),adjacent(i,j));
  for(const i of V) assert.equal(data.distinguished.includes(p[i]),data.distinguished.includes(i));
}
const common=[...V.map(j=>V.map(i=>BigInt(+(i===j)))),
  ...data.masks.map(m=>{assert.ok(Number.isInteger(m) && m>=0 && m<65536 && isIndependent(m));
    return V.map(i=>2n-5n*BigInt(m>>i&1));})];
assert.equal(common.length,46);
const selector=V.map(i=>data.distinguished.includes(i)?-3n:1n);
const result={};
for(const name of ['low','high']) {
  const block=data[name],sign=name==='low'?1n:-1n;
  const basis=[...common,selector.map(x=>sign*x),...block.signed_rows.map(r=>{
    assert.ok(r.length===16 && r.every(Number.isSafeInteger)); return r.map(BigInt); })];
  const terms=block.terms.map(([a,b,v])=>{
    assert.ok(Number.isInteger(a)&&0<=a&&a<basis.length);
    assert.ok(Number.isInteger(b)&&0<=b&&b<basis.length);
    assert.ok(BigInt(v)>0n && ((a<47 && b<47) || a===b));
    return [a,b,BigInt(v)];
  });
  const d=BigInt(block.denominator),claim=BigInt(block.lower_numerator);
  assert.ok(d>0n);
  let smallest=null,largest=null;
  for(const i of V)for(const j of V){
    let c=adjacent(i,j)?d:0n;
    for(const [a,b,t] of terms) for(const p of data.permutations) {
      c-=t*(basis[a][p[i]]*basis[b][p[j]]+basis[b][p[i]]*basis[a][p[j]]);
    }
    if(smallest===null||smallest>c) smallest=c;
    if(largest===null||largest<c) largest=c;
  }
  assert.equal(smallest,claim);
  if(name==='low') {
    assert.equal(150n*claim,37n*d);
    assert.equal(largest,claim);
    const squares=terms.filter(([a,b])=>a===b).flatMap(([a])=>
      data.permutations.map(p=>p.map(i=>basis[a][i])));
    assert.ok(squares.every(v=>ip(v,w)===0n));
    assert.equal(rank(squares),15);
    result.rank=15; result.square_instances=squares.length;
  } else {
    assert.ok(150n*claim>37n*d);
  }
  result[name]={ordered_coefficients:256,terms:terms.length,lower:String(claim),denominator:String(d)};
}
console.log(JSON.stringify({...result,upper_mass:String(mass),upper_ordered_energy:String(e),
  max_independent_mass:String(maximum),independent_sets:independent,minimum:'37/150',unique:true},null,2));
