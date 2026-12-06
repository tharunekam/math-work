import fs from "node:fs";
import {fileURLToPath} from "node:url";
import {boardLevelGraph,fixedInventoryGraph} from "./fixed_inventory_level_graph.mjs";

/** Enumerate all deletions and adjacent level identifications in the stated
 * radii. After identification, any zero-height rectangles must be deleted.
 * The remaining graph is ordered. Empty levels can simply be omitted.
 */
export function variants(original,targetCount,maximumMerges) {
  const V=original.levels.length,E=original.edges.length,graphs=new Map();
  function choose(n,r,start,items,apply){
    if(r===0){apply(items);return;}
    for(let i=start;i<=n-r;i++){items.push(i);choose(n,r-1,i+1,items,apply);items.pop();}
  }
  for(let m=0;m<=maximumMerges;m++)choose(V-1,m,0,[],merges=>{
    const ranks=[0];for(let j=1;j<V;j++)ranks.push(ranks[j-1]+Number(!merges.includes(j-1)));
    const flat=original.edges.map(([u,v])=>[ranks[u],ranks[v]]);
    const eligible=flat.map((e,i)=>e[0]===e[1]?-1:i).filter(x=>x>=0);
    const extra=eligible.length-targetCount;
    if(extra<0)return;
    choose(eligible.length,extra,0,[],del=>{
      const dropped=new Set(del.map(j=>eligible[j]));
      const kept=eligible.filter(i=>!dropped.has(i)),edges=kept.map(i=>flat[i]);
      if(!edges.length)return;
      const nodes=[...new Set(edges.flat())].sort((a,b)=>a-b);
      const index=new Map(nodes.map((j,i)=>[j,i]));
      const compact=edges.map(([u,v])=>[index.get(u),index.get(v)]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
      const key=compact.map(([u,v])=>u+","+v).join("/");
      if(!graphs.has(key))graphs.set(key,{levels:nodes.length,edges:compact,merges:merges.slice(),kept});
    });
  });
  return [...graphs.values()];
}

export function searchRetarget(reference,firstInventory,axis,maximumMerges) {
  const count=39,side=134,labels=Array.from({length:count},(_,i)=>i+1)
    .filter(k=>!(BigInt("0x"+firstInventory)&1n<<BigInt(k-1)));
  const graph=boardLevelGraph(reference.B.concat(reference.H),axis);
  const choices=variants(graph,labels.length,maximumMerges);
  const totals={graphs:0,initialPrunes:{},searchNodes:0,coordinateVectors:0,drawings:0,drawingNodes:0};
  let witness=null;
  for(const candidate of choices){
    const hit=fixedInventoryGraph(side,candidate.levels,candidate.edges,labels),s=hit.stats;
    totals.graphs++;
    if(s.initialPrune)totals.initialPrunes[s.initialPrune]=(totals.initialPrunes[s.initialPrune]??0)+1;
    for(const k of ["searchNodes","coordinateVectors","drawings","drawingNodes"])totals[k]+=s[k];
    if(hit.witness){witness={candidate,tiles:hit.witness};break;}
  }
  return {firstInventory,axis,maximumMerges,available:choices.length,totals,witness};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [refFile,mask,axis,merges,out]=process.argv.slice(2),reference=JSON.parse(fs.readFileSync(refFile,"utf8")).reference;
  fs.writeFileSync(out,JSON.stringify(searchRetarget(reference,mask,Number(axis),Number(merges)),null,2)+"\n");
}
