import fs from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {physicalAdj, exactPhysical, vHull} from './verify-pole-physical-skeleton.mjs';
import {rankMod,poleOrderList} from './verify-pole-extreme-fibers.mjs';
import {physicalTable,adaptiveCatalog} from './verify-pole-296-pyramids.mjs';

function verifyBigLiteral(V,rows,adj,rankMod,packet) {
  const ids0=V.map((_,j)=>j);
  const ident=V[0].map((_,i)=>V[0].map((_,j)=>i===j?1:0));
  const incidence=ident.concat(rows).map(r=>new Set(ids0.filter(i=>V[i].reduce((s,x,j)=>s+x*r[j],0)===0)));
  let face=ids0,ancestors=[];
  for(const row of packet.faces){
    const candidates=incidence.map((s,i)=>({i,ids:face.filter(n=>s.has(n))})).filter(q=>q.ids.length&&q.ids.length<face.length).sort((a,b)=>b.ids.length-a.ids.length);
    const facets=[];for(const q of candidates){if(!facets.some(f=>q.ids.every(n=>f.set.has(n))))facets.push({...q,set:new Set(q.ids)});}
    let best=Infinity,apex=null;
    for(const v of face){const n=facets.reduce((s,q)=>s+(q.set.has(v)?0:q.ids.length**3),0);if(!Number.isSafeInteger(n))throw Error('pulling sum range');if(n<best){best=n;apex=v;}}
    const next=facets.find(q=>q.i===row);if(!next||next.set.has(apex))throw Error('non-facet flag');ancestors.push(apex);face=next.ids;
  }
  const ids=face.concat(ancestors),N=ids.length,W=ids.map(i=>V[i].reduce((a,b)=>a+b,0));
  if(ids.join()!==packet.original_ids.join()||JSON.stringify(ids.map(i=>V[i]))!==JSON.stringify(packet.physical_vertices)||rankMod(packet.physical_vertices)!==16)throw Error('physical identity');
  const weights=packet.tables.map(t=>{if(!/^[1-9][0-9]*$/.test(t.multiplicity)||typeof t.multiplicity!=='string')throw Error('decimal integer multiplicity');return BigInt(t.multiplicity);});
  const total=weights.reduce((s,u)=>s+u,0n);
  const prices=packet.tables.map(t=>{if(t.doubled_halves.length!==N)throw Error('missing half');return t.doubled_halves.map((z,i)=>{
    if(z.length!==16||z.some((a,j)=>!Number.isSafeInteger(a)||a<0||a>2*V[ids[i]][j])||z.reduce((a,b)=>a+b,0)!==W[i])throw Error('physical capacity');
    return adj.map(mask=>z.reduce((s,v,j)=>s+v*((mask>>j)&1),0));
  });});
  let least=null;
  for(let i=0;i<N;i++)for(let j=0;j<=i;j++){
    let cross=0n;
    for(let k=0;k<weights.length;k++){const h=packet.tables[k].doubled_halves[i],price=prices[k][j];const q=h.reduce((s,x,t)=>s+x*price[t],0);if(!Number.isSafeInteger(q))throw Error('unweighted product range');cross+=weights[k]*BigInt(q);}
    const delta=4n*total*BigInt(W[i])*BigInt(W[j])-25n*cross;
    if(delta<0n)throw Error('negative polarized coefficient '+ids[i]+','+ids[j]);if(least===null||delta<least)least=delta;
  }
  if(N*(N+1)/2!==packet.exact_polarized_checks||least!==BigInt(packet.min_residual))throw Error('certificate summary');
  return {representative:297,original_facets:packet.faces,physical_generators:N,projective_dimension:15,positive_tables:weights.length,total_decimal_multiplicity:total.toString(),exact_polarized_inequalities:N*(N+1)/2,least_residual:least.toString()};
}
const read=file=>{
  const content=fs.readFileSync(new URL(file,import.meta.url),'utf8');
  const json=file.endsWith('.json.gz.b64')?gunzipSync(Buffer.from(content.trim(),'base64')).toString('utf8'):content;
  return JSON.parse(json);
};
const source=read('pole-physical-skeleton-input.json').find(p=>p.u===7),rows=exactPhysical(7,source),V=vHull(rows,{cap:60000}).V;
const packet=read(process.argv[2]||'pole-297-facets-30-23-exact.json');
const adjacency=physicalAdj();
if(packet.selectors){
  const orders=poleOrderList(adjacency),opts=adaptiveCatalog(adjacency,orders);
  const buffers=packet.original_ids.map(i=>physicalTable(V[i],adjacency,orders,opts).bytes);
  packet.tables=packet.selectors.map(([key,m])=>{
    const validMultiplicity=typeof m==='string'?/^[1-9][0-9]*$/.test(m):Number.isSafeInteger(m)&&m>0;
    if(!Number.isSafeInteger(key)||key<0||!validMultiplicity)throw Error('invalid selection');
    return {multiplicity:String(m),doubled_halves:buffers.map(b=>Array.from(b.subarray(key*16,key*16+16)))};
  });
}
console.log(JSON.stringify(verifyBigLiteral(V,rows,adjacency,rankMod,packet),null,2));
