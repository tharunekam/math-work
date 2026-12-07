import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
import {dirname,join} from 'node:path';
import {weightPoly,triangulate} from './capacity_geometry.mjs';
import {physicalCheck} from './verify_quadratic_selectors.mjs';
const here=dirname(fileURLToPath(import.meta.url));
const adjacency=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
const mask=24542,poly=weightPoly(adjacency,mask),tri=triangulate(poly),facet=tri.zeroFacet(8);
if(facet.first!==27292 || facet.size!==197 || poly.vertices.length!==310)throw Error('physical cone geometry');
const judge=physicalCheck(adjacency,poly),seen=new Set(),directory=join(here,'facet-certificates');
for(const name of fs.readdirSync(directory).filter(n=>n.startsWith('24542-')&&n.endsWith('.json')).sort()){
 const packet=JSON.parse(fs.readFileSync(join(directory,name),'utf8'));
 if(packet.mask!==mask)throw Error('mask');
 for(const [id,proof] of packet.entries){
  if(id<facet.first||id>=facet.first+facet.size)continue;
  if(seen.has(id))throw Error('duplicate cell '+id);
  judge.inspect(tri.simplex(id).map(i=>poly.vertices[i]),proof);seen.add(id);
 }
}
if(seen.size!==facet.size)throw Error('missing physical cell');
console.log(JSON.stringify({mask,site:8,vertices:poly.vertices.length,facet,...judge.stats}));
