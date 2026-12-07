import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {physicalAdj,blocks,verifySeedForest} from '../../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../../minimal-capacity-triangles/capacity_geometry.mjs';
import {clipPoly} from '../../target-22526/replay-positive-cones.mjs';

const [folder,file]=process.argv.slice(2),certificate=JSON.parse(readFileSync(file));
const seed=JSON.parse(readFileSync(new URL('../../capacity-price-cones/24542-price-forest.json',import.meta.url)));
const adj=physicalAdj(),B=blocks(seed,adj),base=weightPoly(adj,24542);
assert.equal(seed.target,24542);assert.equal(certificate.target,24542);
assert.deepEqual(Object.keys(certificate.roots).sort(),['7','85','87']);
verifySeedForest(seed,adj);
const nb=seed.sites.map(i=>seed.sites.reduce((s,j,k)=>s|((adj[i]>>j&1)<<k),0)),seen=new Set();
function lex(a,b){for(let j=0;j<a.length;j++)if(a[j]!==b[j])return a[j]-b[j];return 0;}
function walk(node,v,rows){
 if(Object.hasOwn(node,'leaf')){
  const key=node.leaf;assert.ok(/^[0-9PN-]+$/.test(key)&&!seen.has(key));seen.add(key);
  const item=certificate.leaves[key];assert.equal(v.length,item.checked.rays);
  for(const w of v)for(const h of rows)assert.ok(h.reduce((s,t,k)=>s+BigInt(t)*BigInt(w[k]),0n)>=0n);
  v.sort(lex);
  const lines=[[v.length,12],nb,...v];
  writeFileSync(join(folder,key+'.txt'),lines.map(w=>w.join(' ')).join('\n')+'\n');
  return;
 }
 const h=node.cut;assert.ok(h.length===12&&h.every(Number.isSafeInteger)&&h.some(x=>x!==0));
 for(const [child,row]of [[node.positive,h],[node.negative,h.map(x=>-x)]]){
  const {vertices}=clipPoly({sites:seed.sites,vertices:v},rows,[row],50000);
  assert.ok(vertices?.length);walk(child,vertices,[...rows,row]);
 }
}
for(const [id,root] of Object.entries(certificate.roots)){
 const code=seed.orbits[Number(id)],I=code>>12,U=code&4095,[num,den]=certificate.cap;
 const cap=seed.sites.map((_,i)=>num-den*((I>>i)&1));
 const extra=B.owner(I).concat(B.choices(I,1,10).map(([m,r])=>m&U?r:r.map(x=>-x)),B.fail(I,U),[cap]);
 const {vertices}=clipPoly(base,B.base,extra,50000);assert.ok(vertices?.length);
 walk(root,vertices,B.base.concat(extra));
}
assert.deepEqual([...seen].sort(),Object.keys(certificate.leaves).sort());
