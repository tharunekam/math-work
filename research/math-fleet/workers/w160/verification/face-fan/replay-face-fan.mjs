import fs from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';

const [p,t,c] = process.argv.slice(2);
if(!c)throw Error('node replay-face-fan.mjs polytope.json triangulation.json certificate.json');
const data=JSON.parse(fs.readFileSync(p));
const archive=JSON.parse(fs.readFileSync(t));
const cert=JSON.parse(fs.readFileSync(c));

// A nonzero minor mod the prime 65521 is also a nonzero real minor.
// Rank upper bounds propagate down the tree from the ambient dimension.
function lowerRank(vectors){
  const mod=65521;
  const norm=x=>(x%mod+mod)%mod;
  const a=vectors.map(r=>r.map(norm));
  let h=0;
  for(let j=0;j<10&&h<a.length;j++){
    const k=a.findIndex((r,i)=>i>=h&&r[j]!==0);
    if(k<0)continue;
    [a[h],a[k]]=[a[k],a[h]];
    for(let i=h+1;i<a.length;i++)if(a[i][j]){
      const t=a[i][j],s=a[h][j];
      for(let u=j;u<10;u++)a[i][u]=norm(s*a[i][u]-t*a[h][u]);
    }
    h++;
  }
  return h;
}
for(let j=2;j*j<=65521;j++)assert(65521%j!==0);
const arr=(n)=>Array.from({length:n},(_,i)=>i);
const nat=x=>typeof x==='string'&&/^(0|[1-9][0-9]*)$/.test(x);
const {vertices, constraints, scale}=data;
assert.equal(scale,archive.scale);
assert.equal(vertices.length,archive.vertexCount);
assert(vertices.every(v=>v.length===10&&v.every(Number.isSafeInteger)&&v.reduce((a,b)=>a+b,0)===scale));
assert(constraints.every(r=>r.length===10&&r.every(Number.isSafeInteger)));
const val=constraints.map(r=>vertices.map(v=>v.reduce((s,x,i)=>s+BigInt(x)*BigInt(r[i]),0n)));
assert(val.every(r=>r.every(x=>x>=0n)));
assert(arr(10).every(i=>constraints.some(r=>r.every((x,j)=>x===Number(i===j)))));
const ns=new Map(cert.nodes.map(n=>[n.face,n]));
assert.equal(ns.size,cert.nodes.length);
const start=ns.get(cert.root);
assert.equal(start.dimension,9);
assert.deepEqual(start.vertices,arr(vertices.length));
const checked=new Set(),cells=new Set();
let duals=0,terms=0,inc=0,paths=0;
const rowValid=j=>Number.isSafeInteger(j)&&0<=j&&j<constraints.length;
function check(n){
  if(checked.has(n.face))return; checked.add(n.face);
  const ids=n.vertices;
  assert.equal(new Set(ids).size,ids.length);
  assert(ids.every(i=>Number.isSafeInteger(i)&&0<=i&&i<vertices.length));
  assert.equal(lowerRank(ids.map(i=>vertices[i])),n.dimension+1);
  if(n.opposite){
    assert.equal(ids.length,n.dimension+1);
    assert.equal(n.opposite.length,ids.length);
    n.opposite.forEach((j,k)=>{
      assert(rowValid(j)&&val[j][ids[k]]>0n);
      assert(ids.every((u,i)=>i===k||val[j][u]===0n));
    });
    return;
  }
  const {apex,facets,children}=n;
  assert(ids.includes(apex)&&facets.every(rowValid)&&new Set(facets).size===facets.length);
  const positive=facets.filter(j=>val[j][apex]>0n);
  assert(positive.length>0);
  assert.deepEqual(children.map(x=>x[0]).sort((a,b)=>a-b),positive.sort((a,b)=>a-b));
  assert.equal(n.duals.length,constraints.length);
  n.duals.forEach(([den,cs],r)=>{
    assert(nat(den)&&BigInt(den)>0n);
    for(const [f,m]of cs)assert(facets.includes(f)&&nat(m)&&BigInt(m)>0n);
    ids.forEach(i=>assert.equal(BigInt(den)*val[r][i],cs.reduce((s,[f,m])=>s+BigInt(m)*val[f][i],0n)));
    duals++; terms+=cs.length;
  });
  for(const [j,key]of children){
    const ch=ns.get(key);
    assert.equal(ch.dimension,n.dimension-1);
    assert(ch.vertices.every(i=>ids.includes(i)&&val[j][i]===0n));
    inc++; check(ch);
  }
}
check(start);
assert.equal(checked.size,ns.size);
function expand(n,apices){
  if(n.opposite){
    const ids=apices.concat(n.vertices).sort((a,b)=>a-b);
    assert.equal(ids.length,10);assert.equal(lowerRank(ids.map(i=>vertices[i])),10);
    cells.add(ids.join(','));paths++;return;
  }
  for(const [_,key] of n.children)expand(ns.get(key),apices.concat(n.apex));
}
expand(start,[]);
assert.equal(cells.size,archive.simplices.length);
assert.deepEqual([...cells].sort(),archive.simplices.map(xs=>xs.join(',')).sort());
console.log(JSON.stringify({verified:true,nodes:checked.size,internalChildLinks:inc,duals,nonzeroTerms:terms,expandedPaths:paths,simplices:cells.size,rankWitnessPrime:65521,certificateSHA256:createHash('sha256').update(fs.readFileSync(c)).digest('hex')}));
