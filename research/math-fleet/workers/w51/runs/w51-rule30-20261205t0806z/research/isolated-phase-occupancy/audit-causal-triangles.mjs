function replay() {
  const records=[];
  let cells=0,checks=0,trajectories=0,forcedTicks=0;
  for(const p of [2,3]) for(let m=0;m<=Math.floor(12/p);m++) {
    const h=p*m,n=2**h,words=2**p-1;
    let good=0,isolated=0,uncounted=0;
    const classes={},sixBitMasks=[];
    for(let x=0;x<n;x++) {
      let flags=0;
      for(let z=1;z<=words;z++) {
        let row=Array.from({length:h},(_,j)=>(x>>>j)&1), packed=x, eligible=true;
        for(let t=0;t<h;t++){
          const w=(z>>>(t%p))&1,next=(z>>>((t+1)%p))&1;
          for(let j=0;j<row.length;j++){checks++;if(row[j]!==((packed>>>j)&1))throw Error("Physical array diverged");}
          if(w && row[0]===next)eligible=false;
          const newer=Array.from({length:row.length-1},(_,j)=>row[j+1]^(row[j]||(j===0?w:row[j-1])));
          cells+=newer.length;
          packed=((packed>>>1)^(packed | ((packed<<1)|w)))&(n-1);
          row=newer;
          forcedTicks++;
        }
        if(eligible)flags|=1<<(z-1);
        trajectories++;
      }
      if(p===3 && h===6)sixBitMasks.push(flags);
      if(flags===0)good++;
      const singles=p===2?3:11;
      if((flags&singles)===0)isolated++;
      if(p===3 && m>=2 && (flags&(4|16|32|64))) {
        const active=Array.from({length:7},(_,j)=>j+1).filter(j=>flags&(1<<(j-1)));
        if(active.some(j=>[3,5,6,7].includes(j) && active.some(k=>k!==j && k+j!==7)))throw Error("Forbidden intersection");
        uncounted++;
        classes[flags]=(classes[flags]||0)+1;
      }
    }
    const x=2**m;
    if(isolated!==(x-1)**p || good!==(p===2?(x-1)**2:Math.max(0,(x-1)**3-(3*x-2))))throw Error("Joint cardinality failed");
    records.push({p,m,h,good,isolated,adjacent_rows:uncounted,adjacent_mask_classes:classes,...(sixBitMasks.length?{surviving_masks_by_six_bit_seed:sixBitMasks}:{})});
  }
  return {array_cell_updates:cells,array_integer_bit_comparisons:checks,forced_trajectories:trajectories,trajectory_ticks:forcedTicks,records};
}
console.log(JSON.stringify(replay(),null,2));
