import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
import {physicalAdj,blocks,verifySeedForest} from '../capacity-price-cones/generate-price-forest.mjs';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {clipPoly} from '../target-22526/replay-positive-cones.mjs';
import {faceFacets} from '../target-22526/replay-price-faces.mjs';
const [src,facetPath,dst]=process.argv.slice(2),tree=JSON.parse(readFileSync(src,'utf8')),F=JSON.parse(readFileSync(new URL('price-forest.json',import.meta.url),'utf8'));
const A=physicalAdj(),P=weightPoly(A,24543),B=blocks(P,A);verifySeedForest(F,A);
assert.equal(F.orbits[tree.index],8192*tree.I+tree.U);
const extra=B.owner(tree.I).concat(B.choices(tree.I,1,10).map(([v,r])=>v&tree.U?r:r.map(x=>-x)),B.fail(tree.I,tree.U));
const rows=B.base.concat(extra),V=clipPoly(P,B.base,extra,5000).vertices,leaves=[];
function scan(t,face,anchors,path){
 if(t.terms||t.pending){leaves.push({t,ids:anchors.concat(face),path});return;}
 const facets=faceFacets(V,rows,face);
 for(const child of t.children)scan(child.tree,facets.find(f=>f[0]===child.row)[1],[...anchors,t.pull],[...path,child.row]);
}
scan(tree,V.map((_,i)=>i),[],[]);


const leaf=leaves.find(l=>l.path.join(',')===facetPath);assert.ok(leaf);
const pool=new Map();
for(const other of leaves)for(const policy of other.t.terms||[]){
 if(policy.kind==='greedy-pair')pool.set([policy.I,policy.J,policy.style||0].join(),{I:policy.I,J:policy.J,style:policy.style||0,kind:policy.kind});
}
const {rootSharpPolicies}=await import('./sharp-price-menu.mjs');
const {sharpPolicies}=rootSharpPolicies(A,P,tree.I,tree.U);
const data={index:tree.index,path:leaf.path,vertices:leaf.ids.map(i=>V[i]),neighborMasks:B.nb,greedyPolicies:[...pool.values()],sharpPolicies};
writeFileSync(dst,JSON.stringify(data)+'\n');
console.log(JSON.stringify({vertices:data.vertices.length,seed_policies:pool.size}));
