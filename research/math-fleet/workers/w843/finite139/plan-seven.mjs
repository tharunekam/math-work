import {pathToFileURL} from "node:url";
import { readFileSync } from "node:fs";

export function deeperPlan(cutoff,width,primes,fixed,preferred=[]) {
 const mod=(n,p)=>(n%p+p)%p,lab=a=>a.slice(1).join('-'),all=[];function choices(i,rs){if(i===fixed.length){all.push(rs);return}for(let r=0;r<(i===0?1:fixed[i]);r++)choices(i+1,rs.concat(r))}choices(0,[]);
 const allSites=new Map(all.map(row=>[lab(row),Array.from({length:width},(_,i)=>i+1).filter(n=>fixed.every((p,i)=>n%p!==row[i]))]));
 const labels=all.map(lab),graph=new Map(labels.map(x=>[x,new Map()]));let candidates=0;
 for(const r of all){const src=lab(r),pts=allSites.get(src),arcs=graph.get(src);if(!pts.length)throw Error('empty survival set');
   arcs.set(src,{source:src,target:src,sign:1,shift:0});
   for(const sign of [1,-1]) {
     const low=sign===1?1-pts[0]:1+pts.at(-1),hi=sign===1?width-pts.at(-1):width+pts[0];
     for(let shift=low;shift<=hi;shift++){const target=fixed.map((p,i)=>mod(sign*r[i]+shift,p));if(target[0]!==0)continue;const dst=lab(target),dest=new Set(allSites.get(dst));if(!pts.every(n=>dest.has(sign*n+shift)))throw Error('failed affine site map');candidates++;if(!arcs.has(dst))arcs.set(dst,{source:src,target:dst,sign,shift})}
   }
 }
 for(const x of labels)for(const y of graph.get(x).keys())for(const z of graph.get(y).keys())if(!graph.get(x).has(z))throw Error('transitivity failed');
 const comp=[],done=new Set();for(const x of labels)if(!done.has(x)){const group=labels.filter(y=>graph.get(x).has(y)&&graph.get(y).has(x));group.forEach(y=>done.add(y));comp.push(group)}
 const sources=comp.filter(group=>!labels.some(y=>!group.includes(y)&&graph.get(y).has(group[0])));const representatives=sources.map(group=>preferred.find(x=>group.includes(x))||group[0]);
 const links=labels.filter(t=>!representatives.includes(t)).map(t=>{const s=representatives.find(s=>graph.get(s).has(t));if(!s)throw Error('unreached phase');const edge=graph.get(s).get(t);let checks=0;for(const n of allSites.get(s))for(const p of primes){const dst=edge.sign*n+edge.shift;if(mod(edge.sign*(dst%p-edge.shift),p)!==n%p)throw Error('failed residue inverse');checks++}return {...edge,checks}});
 return {cutoff,width,fixed_primes:fixed,profiles:labels.length,all_affine_maps:candidates,distinct_directed_edges:[...graph.values()].reduce((n,a)=>n+a.size,0),equivalence_classes:comp.length,minimal_classes:sources,representatives,transports:links,identities:links.reduce((n,a)=>n+a.checks,0),minimality:'Every source equivalence class has no incoming map from any other class. The adjacency relation, including identity maps, was checked to be transitive on this finite set.'}
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const w = JSON.parse(readFileSync(new URL("./witness139.json", import.meta.url), "utf8"));
  const plan = deeperPlan(w.cutoff, w.length + 1, w.primes, [2,3,5,7], ["0-2-0"]);
  process.stdout.write(JSON.stringify(plan, null, 2) + "\n");
}
