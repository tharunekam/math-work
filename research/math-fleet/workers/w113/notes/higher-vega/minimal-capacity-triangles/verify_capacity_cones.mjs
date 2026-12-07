import {readFileSync} from 'node:fs';
import {weightPoly,triangulate} from './capacity_geometry.mjs';
import {physicalCheck} from './verify_mixed_selectors.mjs';

const read=path=>JSON.parse(readFileSync(new URL(path,import.meta.url)));
const adjacency=read('../maximum-degree-policies.json').adjacencyMasks;
const domains=read('proved-capacity-cones.json');
for(const entry of domains){
  const poly=weightPoly(adjacency,entry.mask,2,5),tri=triangulate(poly);
  const {first,size}=tri.zeroFacet(entry.zeroSite);
  const apex=poly.sites.filter((_,k)=>poly.vertices[0][k]!==0);
  if(String(apex)!==String(entry.apexSites)||!poly.vertices[0].every(x=>x===0||x===1)||apex.length!==5)
    throw Error('apex capacities');
  if(apex.some(i=>apex.reduce((s,j)=>s+(adjacency[i]>>j&1),0)!==2))
    throw Error('apex pentagon');
  if(first!==entry.scope.first||size!==entry.scope.size||
     poly.vertices.filter(v=>v[poly.sites.indexOf(entry.zeroSite)]===0).length!==entry.facetRays)
    throw Error('facet geometry');
  const seen=new Set(),checker=physicalCheck(adjacency,poly);
  for(const filename of entry.files){
    const chunk=read(filename);if(chunk.mask!==entry.mask)throw Error('source mask');
    for(const [i,proof] of chunk.entries){
      if(!Number.isInteger(i)||i<first||i>=first+size||seen.has(i))throw Error('duplicate or outside simplex');
      checker.inspect(tri.simplex(i).map(k=>poly.vertices[k]),proof);seen.add(i);
    }
  }
  if(seen.size!==size||JSON.stringify(checker.stats)!==JSON.stringify(entry.stats))throw Error('coverage');
  console.log(JSON.stringify({mask:entry.mask,...checker.stats}));
}
