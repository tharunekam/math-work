import {makeFreeRegionFilter,addFreeRegions} from "./free_region_filter.mjs";
import {fourCornerSearch} from "./signed_four_corner_coordinates.mjs";

export function repairPartialSquare(seed,minimum,maximum,nodeLimit=50000) {
  const partial=seed.pieces.map(({k,x,y,width,height})=>[k,x,y,width,height]);
  const bits=BigInt("0x"+seed.need);
  const labels=Array.from({length:seed.n},(_,i)=>i+1).filter(k=>bits&(1n<<BigInt(k-1)));
  if(labels.reduce((sum,k)=>sum+k*(k+1),0)!==seed.side**2)throw Error("wrong final area");
  const current=new Set(partial.map(t=>t[0]));
  if(current.size!==partial.length||partial.some(t=>!labels.includes(t[0])))throw Error("invalid seed labels");
  const missing=labels.filter(k=>!current.has(k));
  const regions=addFreeRegions(seed.side,partial);
  const feasible=makeFreeRegionFilter(seed.side,regions);
  const stats={trials:0,initialCuts:0,exhausted:0,limited:0,nodes:0};
  let witness=null,successfulRelease=null;
  function visit(start,released,free) {
    if(witness)return;
    if(released.length>=minimum){
      stats.trials++;
      if(!feasible(free,missing.concat(released))){stats.initialCuts++;stats.exhausted++;}
      else {
        const fixed=partial.filter(t=>!free.has(t[0]));
        const out=fourCornerSearch(seed.side,labels,[],[],{fromEmpty:true,draws:1,
          seed:314229,largeFirst:true,fixed,cap:nodeLimit});
        stats.nodes+=out.stats.nodes;stats.exhausted+=out.stats.exhausted;stats.limited+=out.stats.limited;
        if(out.witness){witness=out.witness;successfulRelease=[...released];return;}
      }
    }
    if(released.length>=maximum)return;
    for(let i=start;i<partial.length;i++){
      const k=partial[i][0];free.add(k);released.push(k);
      visit(i+1,released,free);
      released.pop();free.delete(k);
      if(witness)break;
    }
  }
  visit(0,[],new Set([0]));
  return {n:seed.n,side:seed.side,need:seed.need,initialMissing:missing,initialGap:seed.gap,
    minimum,maximum,nodeLimit,stats,witness,successfulRelease};
}
