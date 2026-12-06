export function repairPhysicalSeeds(goals,boards,search,maxExtraRemoved=1,cap=20000) {
  const index=new Map(boards.map(r=>[r.mask,r])),summary=[];
  for(const requirement of goals){
    if(requirement.count>30)continue;
    const wanted=BigInt("0x"+requirement.need);
    const labels=Array.from({length:requirement.n},(_,i)=>i+1)
      .filter(k=>wanted&(1n<<BigInt(k-1)));
    const row={n:requirement.n,known:requirement.known,need:requirement.need,side:requirement.side,
      trials:0,exhausted:0,limited:0,nodes:0,closest:null,witness:null};
    for(const drawing of requirement.drawings){
      const board=index.get(drawing.base);
      const shared=board.tiles.filter(t=>labels.includes(t[0]));
      function visit(removed,next){
        if(row.witness)return;
        const disabled=new Set(removed), fixed=shared.filter(t=>!disabled.has(t[0]));
        const run=search(requirement.side,labels,[],[],{fromEmpty:true,draws:1,seed:314229,
          cap,largeFirst:true,saveNear:true,fixed});
        row.trials++;
        row.exhausted+=run.stats.exhausted;
        row.limited+=run.stats.limited;
        row.nodes+=run.stats.nodes;
        if(run.witness){row.witness=run.witness;return;}
        if(run.near&&(!row.closest||run.near.area<row.closest.area))
          row.closest={...run.near,seed:drawing.base,removed:[...removed]};
        if(removed.length<maxExtraRemoved)
          for(let i=next;i<shared.length;i++)visit([...removed,shared[i][0]],i+1);
      }
      visit([],0);
      if(row.witness)break;
    }
    summary.push(row);
    if(row.witness)break;
  }
  return summary;
}
