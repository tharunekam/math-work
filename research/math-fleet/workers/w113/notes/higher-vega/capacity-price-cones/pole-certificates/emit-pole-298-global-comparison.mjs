import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {physicalAdj,exactPhysical,vHull} from './verify-pole-physical-skeleton.mjs';
import {poleOrderList} from './verify-pole-extreme-fibers.mjs';
import {physicalTable,adaptiveCatalog} from './verify-pole-296-pyramids.mjs';
const get=n=>JSON.parse(readFileSync(new URL(n,import.meta.url)));
const out=process.argv[2];if(!out)throw Error('provide a temporary output directory');mkdirSync(out,{recursive:true});
const rows=exactPhysical(63,get('pole-physical-skeleton-input.json').find(a=>a.u===63)),V=vHull(rows).V,G=physicalAdj();if(V.length!==14367)throw Error('original 298 rays');
const seed=get('pole-298-facet-8-copositive.json'),step=get('pole-298-inner-faces.json').extension;
const extra=seed.synchronized.ids.concat(seed.independent.map(e=>e.id)),face=V.flatMap((v,i)=>v[8]===0?[i]:[]).concat(541);
let ids=face.filter(i=>!extra.includes(i)&&!seed.omitted.includes(i)).concat(extra);
let laws=[];
for(let k=0;k<seed.mixture.length;k++){
 for(const [,group]of seed.synchronized.partitions[k])for(const [,a]of seed.independent[0].options[k])for(const [,b]of seed.independent[1].options[k]){
  const z=Object.fromEntries(extra.map((id,h)=>[id,h<group.length?group[h]:h===group.length?a:b]));
  laws.push({origin:k,special:z});
 }
}
for(const st of step){
 ids=ids.filter(i=>!st.drop.includes(i)).concat(st.added);
 laws=st.new_tickets.map(([old,m,z])=>({origin:laws[old].origin,mass:String(m),special:{...laws[old].special,[st.added]:z}}));
}
if(ids.length!==1265)throw Error('original 1265 subgroup');
const mass=laws.reduce((v,a)=>v+BigInt(a.mass),0n),den=seed.mixture.reduce((v,a)=>v+BigInt(a[1]),0n);
seed.mixture.forEach((a,j)=>{const p=laws.filter(s=>s.origin===j).reduce((v,h)=>v+BigInt(h.mass),0n);if(p*den!==mass*BigInt(a[1]))throw Error('primary marginal');});
const order=poleOrderList(G),options=adaptiveCatalog(G,order),n=seed.mixture.length;
const raw=new Uint16Array(16*V.length*n);
V.forEach((v,i)=>{const tab=physicalTable(v.slice(),G,order,options).bytes;seed.mixture.forEach(([k],j)=>raw.set(tab.subarray(16*k,16*(k+1)),16*(i*n+j)));});
writeFileSync(join(out,'rows.u16'),Buffer.from(raw.buffer));
writeFileSync(join(out,'original.json'),JSON.stringify({rows,V,G,ids,laws,mixture:seed.mixture})+'\n');
