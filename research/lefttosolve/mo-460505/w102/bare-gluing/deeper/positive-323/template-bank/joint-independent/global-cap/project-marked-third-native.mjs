import {promoteMarkedPlane} from './conditional-native-certified-fragments.mjs';
import {conditionalAllPlaneMask} from './project-all-conditional-planar-cells.mjs';

// Native spaces are distinct because they represent distinct compulsory
// signed long-line supports in the original admissible host catalogue.
export function projectMarkedThird(g, pair, bare, fixed, rows, domains, priorNegatives, sha) {
  const N=g.N, seeds=[931,934,1018,1419,2150,2049,2087,212];
  const shareCompatible=(a,b)=>{
    const match=a.space.filter(d=>b.space.includes(d));
    return match.length<=1&&match.every(d=>a.short.includes(d)&&b.short.includes(d));
  };
  function compatible(ms) {
    for(let i=1;i<ms.length;i++)for(let j=0;j<i;j++)if(!shareCompatible(ms[i],ms[j]))return false;
    const Q=new Set([1,...ms.flatMap(m=>m.short)]), eq=[[38,85],[119,1310],[314,1260],[423,460],[870,884]];
    for(const [a,b] of eq)if(Q.has(a)||Q.has(b)){Q.add(a);Q.add(b);}
    for(const m of ms)if(m.cells.some(([d,t])=>t&&Q.has(d)))return false;
    const xs=[...Q];for(let i=1;i<xs.length;i++)for(let j=0;j<i;j++){
      if(Q.has(g.rep[g.add(xs[i],xs[j])])||Q.has(g.rep[g.sub(xs[i],xs[j])]))return false;
    }
    return true;
  }
  const ids=fixed.map(m=>[m.support,m.id]);
  if(!compatible(fixed))return {fixed:ids,outcome:'incompatible projective native spaces or known short cap'};
  const third=promoteMarkedPlane(g,pair.state,pair.physical,bare,fixed,sha,seeds);
  if(third.conflict)return {fixed:ids,outcome:'physical contradiction',chart:third.chart||null,conflict:third.conflict,chart_steps:third.steps};
  const projected=conditionalAllPlaneMask(g,third.physical),all=[projected.mask,...priorNegatives],kept=[],empty=[];
  for(const [s,,count,encoded] of domains){
    if(fixed.some(m=>m.support===s))continue;
    const b=Uint8Array.fromBase64(encoded),alive=[],fail=[];let seen=0;
    for(const row of rows[s]){const j=row.id-1;if(!(b[j>>3]&(1<<(j&7))))continue;seen++;
      const bad=row.cells.find(([d,t])=>{const k=N*d+t;return all.some(B=>B[k>>3]&(1<<(k&7)));});
      if(bad)fail.push([row.id,'signed plane restriction',...bad]);else if(!compatible([...fixed,row]))fail.push([row.id,'projective space or cap']);else alive.push(row.id);
    }
    if(seen!==count)throw Error('incomplete parent signed domain '+s);
    const raw=new Uint8Array(Math.ceil((alive.at(-1)||0)/8));for(const id of alive)raw[(id-1)>>3]|=1<<((id-1)&7);kept.push([s,count,alive.length,raw.toBase64()]);
    if(!alive.length)empty.push([s,fail]);
  }
  kept.sort((a,b)=>a[2]-b[2]||a[0]-b[0]);return {fixed:ids,outcome:empty.length?'empty compulsory native support':'bounded unresolved',complete_empty_supports:empty,signed_supports:kept,chart_steps:third.steps,stable:third.stable,physical_sha256:sha(third.physical),signed_mask_sha256:sha(projected.mask),positive_exterior_triples:projected.evaluations};
}
