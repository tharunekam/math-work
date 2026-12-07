import assert from 'node:assert/strict';
import {blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {clipPoly} from '../target-22526/replay-positive-cones.mjs';
import {faceFacets} from '../target-22526/replay-price-faces.mjs';

// Reconstruct the original corner order from signed cone rows and geometric pulls.
export function originalPullChart(seed,poly,adj,root,path) {
 const n=poly.sites.length,code=seed.orbits[root.index],B=blocks(poly,adj);
 assert.equal(code,2**n*root.I+root.U);
 const extra=B.owner(root.I).concat(B.choices(root.I,1,10).map(([bits,row])=>bits&root.U?row:row.map(x=>-x)),B.fail(root.I,root.U));
 const V=clipPoly(poly,B.base,extra,root.geometry_limit||5000).vertices;
 assert.ok(V?.length);
 const rows=B.base.concat(extra),anchors=[];
 let face=V.map((_,i)=>i),node=root;
 for(const row of path) {
  assert.ok(Number.isInteger(node.pull)&&face.includes(node.pull));
  const part=faceFacets(V,rows,face).find(([k,ids])=>k===row&&!ids.includes(node.pull));
  assert.ok(part);const child=node.children.find(q=>q.row===row);assert.ok(child);
  anchors.push(node.pull);face=part[1];node=child.tree;
 }
 return {vertices:anchors.concat(face).map(i=>V[i]),rootVertices:V,node,neighborMasks:B.nb};
}
