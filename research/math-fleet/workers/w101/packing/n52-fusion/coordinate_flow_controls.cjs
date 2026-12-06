"use strict";
const {supports,domains,flow,propagate,search}=require("./coordinate_flow.cjs");
function controls(cases){
  let rnd=1204705;
  const random=n=>((rnd=(Math.imul(rnd,1664525)+1013904223)>>>0)%n);
  let supportTests=0,allowedTerms=0,physicalChoices=0,witnesses=0;
  for(let t=0;t<1400;t++){
    const groups=Array.from({length:random(6)},()=>[...new Set(Array.from({length:1+random(4)},()=>random(13)-6))]);
    const target=random(39)-19,ref=groups.map(()=>new Set());let yes=false;
    function walk(i,total,choices){
      if(i===groups.length){
        if(total===target){yes=true;choices.forEach((v,j)=>ref[j].add(v));}
        return;
      }
      for(const v of groups[i])walk(i+1,total+v,[...choices,v]);
    }
    walk(0,0,[]);
    const ans=supports(groups,target);
    if(Boolean(ans)!==yes||ans&&ans.some((q,j)=>q.size!==ref[j].size||[...q].some(v=>!ref[j].has(v))))
      throw Error("Signed subset support disagrees with exhaustive tuples");
    supportTests++;allowedTerms+=ref.reduce((sum,set)=>sum+set.size,0);
  }
  for(const row of cases){
    const b=row.first_square,physical=b.coordinates.map(([k,x,y,width,height])=>({k,x,y,width,height}));
    for(const radius of [0,1,2,3,4])for(let repeat=0;repeat<2;repeat++){
      const center=physical.map(p=>({...p,x:Math.max(0,p.x+random(2*radius+1)-radius),y:Math.max(0,p.y+random(2*radius+1)-radius)}));
      const ds=domains(b.side,center,radius),stats={edge_values:0,strip_values:0,pair_values:0};
      const reduced=propagate(b.side,ds,stats);
      if(!reduced)throw Error("Pruned a known tiling");
      for(const axis of [0,1])for(let i=0;i<physical.length;i++){
        const p=physical[i],rot=p.width-p.k,pos=axis===0?p.x:p.y;
        if(!reduced[axis][i].some(v=>v.rot===rot&&v.pos===pos))throw Error("Erased a known placement");
        physicalChoices++;
      }
      const result=search(b.side,center,radius,200);
      if(result.status!=="witness")throw Error("Failed to reconstruct the known square");
      witnesses++;
    }
  }
  return {supportTests,allowedTerms,physicalChoices,witnesses};
}
module.exports={controls};
if(require.main===module){
  const fs=require("node:fs");
  console.log(JSON.stringify(controls(JSON.parse(fs.readFileSync(process.argv[2],"utf8")).cases)));
}