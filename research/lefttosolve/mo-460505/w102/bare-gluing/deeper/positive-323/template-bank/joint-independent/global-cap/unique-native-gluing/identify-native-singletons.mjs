import {readFileSync,writeFileSync} from "node:fs";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
if(!Uint8Array.fromBase64)Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,'base64'));
const own=(await import(pathToFileURL(resolve(process.argv[4])))).sampleNativeData;
const rebuild=(await import(pathToFileURL(resolve(process.argv[5])))).rebuildScopedNativeTables;
const cat=JSON.parse(readFileSync(process.argv[2])).coordinate_catalogue,bank=JSON.parse(readFileSync(process.argv[3]));
const g=own(cat,[]),N=2187,canon=(d,t)=>Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)])*N+t;
const H=rebuild(g,cat,bank.signed_domains).flat(),roots=new Set(g.initial.flatMap(v=>[...v.axes,v.hole]));
const maps=new Map;const rowByKey=new Map;for(const h of H){const key=h.support*10000+h.id;rowByKey.set(key,h);
 for(const k of new Set(h.cells.filter(([d,t])=>t>0&&g.D[d]<0).map(([d,t])=>canon(d,t)))){const d=k/N|0,t=k%N;if(![d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)],g.rep[t]].some(a=>roots.has(a)))continue;
 if(!maps.has(k))maps.set(k,new Set);maps.get(k).add(key);}}
const only=new Map;for(const [k,ids]of maps)if(ids.size===1){const [id]=ids; if(!only.has(id))only.set(id,[]);only.get(id).push(k);}
const ranked=[...only].sort((a,b)=>b[1].length-a[1].length||a[0]-b[0]).map(([key,ante])=>({...rowByKey.get(key),uniquely_implied_by:ante}));writeFileSync(process.argv[6],JSON.stringify({cases:ranked})+"\n");console.log(JSON.stringify({rows:H.length,lines_with_any_native:maps.size,unique_line_antecedents:[...only.values()].reduce((s,a)=>s+a.length,0),unique_rows:only.size,sample:ranked.slice(0,3).map(v=>[v.support,v.id,v.uniquely_implied_by])}));
