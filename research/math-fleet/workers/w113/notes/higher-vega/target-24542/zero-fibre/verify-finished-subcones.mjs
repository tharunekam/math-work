import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalAdj,blocks,verifySeedForest} from '../../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../../minimal-capacity-triangles/capacity_geometry.mjs';
import {clipPoly} from '../../target-22526/replay-positive-cones.mjs';
import {verifyHardPricePacket} from '../verify_price_checkpoint.mjs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
const low=read('../../capacity-price-cones/24542-price-forest.json');
const upper=read('../../target-24543/price-forest.json');
const variant=process.argv[2]||'36-9-0';
assert.ok(['36-9-0','58-61'].includes(variant));
const proof=read('original-225-'+variant+'-only.json');
const binding=read(variant==='58-61'?'subcone-87-58-61-rays.json':'subcone-87-physical-rays.json'),A=physicalAdj();
const zeroCount=variant==='58-61'?395:66;
function signed(seed,index){
 const B=blocks(seed,A),code=seed.orbits[index],n=seed.sites.length,I=Math.floor(code/2**n),U=code%(2**n);
 return {code,B,I,U,extra:B.owner(I).concat(B.choices(I,1,10).map(([m,h])=>m&U?h:h.map(v=>-v)),B.fail(I,U))};
}
verifySeedForest(low,A);verifySeedForest(upper,A);
const h=signed(upper,225),l=signed(low,87);
assert.equal(proof.index,225);assert.equal(proof.I,h.I);assert.equal(proof.U,h.U);
const vertices=clipPoly(weightPoly(A,24543),h.B.base,h.extra,16000).vertices;
assert.equal(vertices.length,4936);
const allRows=h.B.base.concat(h.extra);
const dot=(a,b)=>a.reduce((s,t,k)=>s+BigInt(t)*BigInt(b[k]),0n);
let face=vertices.map((_,i)=>i),apices=[],node=proof;
for(const [step,row]of binding.path.entries()){
 assert.equal(node.pull,binding.pulling_apices[step]);assert.ok(face.includes(node.pull));
 apices.push(node.pull);assert.ok(dot(vertices[node.pull],allRows[row])>0n);
 face=face.filter(i=>dot(vertices[i],allRows[row])===0n);
 node=node.children.find(c=>c.row===row).tree;
}
const ids=apices.concat(face);assert.deepEqual(ids,binding.upper_original_ids);
function done(node){
 if(node.pending)return false;
 if(node.pull!==undefined)return node.children.every(q=>done(q.tree));
 if(node.bisect)return done(node.left)&&done(node.right);
 return Array.isArray(node.terms)&&node.terms.length>0;
}
assert.ok(done(node));
const stock=verifyHardPricePacket({mask:24543,cores:[proof],allowPending:true},{sites:upper.sites},upper,A,{[h.code]:vertices});
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
function rank(rows){
 let r=0,mat=rows.map(v=>v.map(BigInt));for(let j=0;j<12;j++){
  const i=mat.findIndex((v,i)=>i>=r&&v[j]!==0n);if(i<0)continue;[mat[i],mat[r]]=[mat[r],mat[i]];
  for(let k=r+1;k<mat.length;k++)if(mat[k][j]!==0n){
   const w=mat[k].map((v,t)=>mat[r][j]*v-mat[k][j]*mat[r][t]),g=w.reduce(gcd,0n);
   mat[k]=g?w.map(v=>v/g):w;
  }
  r++;
 }return r;
}
for(const {perm,vacant} of binding.physical_maps){
 assert.deepEqual([...perm,vacant].sort((a,b)=>a-b),Array.from({length:13},(_,i)=>i));
 for(let i=0;i<12;i++)for(let j=0;j<12;j++){
  assert.equal(A[low.sites[i]]>>low.sites[j]&1,A[upper.sites[perm[i]]]>>upper.sites[perm[j]]&1);
 }
 const rays=ids.filter(i=>vertices[i][vacant]===0).map(i=>perm.map(k=>vertices[i][k]));
 assert.equal(rays.length,zeroCount);assert.equal(rank(rays),12);
 for(const v of rays)for(const row of l.B.base.concat(l.extra))assert.ok(dot(v,row)>=0n);
}
console.log(JSON.stringify({upper:225,path:binding.path,lower:87,upper_rays:vertices.length,chart_rays:ids.length,
  projected_rays_per_embedding:zeroCount,physical_rank:12,embeddings:binding.physical_maps.length,stock}));
