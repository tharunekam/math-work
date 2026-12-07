import assert from 'node:assert/strict';
import {readFileSync, writeFileSync, renameSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {weightPoly} from '../minimal-capacity-triangles/capacity_geometry.mjs';
import {blocks, physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import {clipPoly} from '../target-22526/replay-positive-cones.mjs';
import {faceFacets} from '../target-22526/replay-price-faces.mjs';
import {verifyHardPricePacket} from '../target-24542/verify_price_checkpoint.mjs';
import {rootSharpPolicies} from './sharp-price-menu.mjs';
import {weightedPentagonMenu} from './weighted-pentagon-menu.mjs';
import {quickPriceCone} from './sharp-repaired-price.mjs';
import {makeCornerOracle} from './active-corner-price.mjs';
import {scaledStarMaster} from './schur-star-master.mjs';
import {schurPortfolio} from './physical-schur-pricer.mjs';

export function atPath(root, path) {
  let node = root;
  for (const row of path) {
    const child = node.children?.find(c => c.row === row);
    assert.ok(child, 'missing original signed facet '+row);
    node = child.tree;
  }
  return node;
}

export function pendingFacets(root, path=[]) {
  if (root.pending) return [{path, rays:root.n}];
  if (root.terms) return [];
  if (root.bisect) {
    assert.ok(!pendingFacets(root.left).length && !pendingFacets(root.right).length,
      'an incomplete midpoint bisection needs its own chart indices');
    return [];
  }
  return root.children.flatMap(c => pendingFacets(c.tree, [...path,c.row]));
}

export function priceSubfacets(root, path, seed, bank, {rounds=85, seedLimit=240}={}) {
  const A=physicalAdj(), P=weightPoly(A,24543), B=blocks(P,A);
  const code=seed.orbits[root.index];
  assert.equal(code,8192*root.I+root.U);
  const extra=B.owner(root.I).concat(
    B.choices(root.I,1,10).map(([mask,row])=>mask&root.U ? row : row.map(v=>-v)),
    B.fail(root.I,root.U));
  const rows=B.base.concat(extra);
  const V=clipPoly(P,B.base,extra,root.geometry_limit||5000).vertices;
  assert.ok(V?.length,'incomplete original geometry');
  const anchors=[];
  let face=V.map((_,i)=>i),node=root;
  for(const row of path) {
    const child=node.children.find(c=>c.row===row);
    const facet=faceFacets(V,rows,face).find(([r])=>r===row);
    assert.ok(facet && child && !facet[1].includes(node.pull));
    anchors.push(node.pull);
    face=facet[1];
    node=child.tree;
  }
  assert.ok(node.pending);
  assert.equal(node.n,anchors.length+face.length);
  const facets=faceFacets(V,rows,face);
  let pull=-1, best=Infinity;
  for(const i of face) {
    const opposite=facets.filter(([,vertices])=>!vertices.includes(i));
    if(!opposite.length) continue;
    const cost=opposite.reduce((s,[,vertices])=>
      s+((anchors.length+1+vertices.length)/node.n)**2.15,0)+0.018*opposite.length;
    if(cost<best) {pull=i;best=cost;}
  }
  assert.ok(pull>=0);
  const opposite=facets.filter(([,vertices])=>!vertices.includes(pull));
  const children=opposite.map(([row,vertices])=>({row,tree:{n:anchors.length+1+vertices.length,pending:true}}));
  const candidates=[...(bank.owners[root.I]||[]),...bank.all.slice(0,seedLimit)];
  const seedPolicies=[...new Map(candidates.map(v=>[v.slice(0,3).join(','),v.slice(0,3)])).values()];
  const sharpPolicies=rootSharpPolicies(A,P,root.I,root.U).sharpPolicies;
  let priced=0;
  for(const child of children.slice().sort((x,y)=>x.tree.n-y.tree.n)) {
    const facet=opposite.find(([row])=>row===child.row)[1];
    const vertices=[...anchors,pull,...facet].map(i=>V[i]);
    const menu=weightedPentagonMenu(vertices,B.nb,root.I);
    const proof=quickPriceCone(A,{sites:P.sites,vertices},{
      extended:true,sharpPolicies,seedPolicies,
      weightedSharpPolicies:menu.ok?menu.labelsByVector:null,
      portfolioMaster:scaledStarMaster({rounds,schur:schurPortfolio}),
      activeColumnOracle:makeCornerOracle({rounds:5,starts:3,sweeps:4})
    });
    if(proof) {child.tree=proof;priced++;}
  }
  if(!priced)return {index:root.index,path,priced:0,total:children.length};
  delete node.n;
  delete node.pending;
  Object.assign(node,{pull,children});
  const stock=verifyHardPricePacket({mask:24543,allowPending:true,cores:[root]},P,seed,A,{[code]:V});
  return {index:root.index,path,priced,total:children.length,subtree:node,stock};
}

if(fileURLToPath(import.meta.url)===process.argv[1]) {
  const [rootPath, pathJSON, output]=process.argv.slice(2);
  assert.ok(rootPath && pathJSON && output,'expected original tree, JSON facet path, and output file');
  const read=p=>JSON.parse(readFileSync(p,'utf8'));
  const root=read(rootPath), seed=read(new URL('price-forest.json',import.meta.url));
  const proof=priceSubfacets(root,JSON.parse(pathJSON),seed,read(new URL('certified-greedy-bank.json',import.meta.url)));
  if(proof.priced){
    writeFileSync(output+'.tmp',JSON.stringify(proof)+'\n');
    renameSync(output+'.tmp',output);
  }
  console.log(JSON.stringify({index:proof.index,path:proof.path,priced:proof.priced,total:proof.total,stock:proof.stock}));
}
