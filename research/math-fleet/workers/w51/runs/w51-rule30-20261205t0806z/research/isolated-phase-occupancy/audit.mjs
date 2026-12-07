function audit() {
  const rows=[];
  let seeds=0, physicalWords=0, checkedTicks=0, phaseMemberships=0;
  for(let p=2;p<=13;p++) for(let m=1;m<=8;m++){
    const h=p*m;
    if(h>20)continue;
    const boundary=2**h, words=2**p, traceMask=words-1, fullCheck=boundary*(words-1)<=2500000;
    let phaseSuccess=0, bothSuccess=0, extra=0, h1Pairs=0, pulsePairs=0;
    const on=(z,t)=>(z>>>(t%p))&1;
    const interval=(y,w)=>(y>>>1) ^ (y | ((y<<1)|w));
    const wordData = fullCheck?Array.from({length:words-1},(_,i)=>{
      const z=i+1;
      return {z,adjacent:Array.from({length:p},(_,i)=>on(z,i)&&on(z,i+1)).some(Boolean)};
    }):[];
    for(let x=0;x<boundary;x++){
      let y=x,white=0;
      for(let t=0;t<h;t++){
        if(!(y&1))white|=1<<(t%p);
        y=interval(y,0)&(boundary-1);
      }
      const marked=white===traceMask;
      phaseSuccess+=+marked;
      for(let r=0;r<p;r++)phaseMemberships+=+((white>>>r)&1);
      if(!fullCheck)continue;
      let all=true,allIsolated=true;
      for(const {z,adjacent} of wordData) {
        y=x;
        let hit=false;
        for(let t=0;t<h;t++){
          const b=on(z,t),next=on(z,t+1);
          checkedTicks++;
          if(b && (y&1)===next){hit=true;break;}
          y=interval(y,b)&(boundary-1);
        }
        physicalWords++;
        if(hit)continue;
        all=false;
        if(adjacent)h1Pairs++;
        else {allIsolated=false;pulsePairs++;}
      }
      if(allIsolated!==marked)throw Error("Canonical isolated forcing differs from the autonomous phase test");
      bothSuccess+=+all;
      extra+=+(marked&&!all);
    }
    if(phaseSuccess!==(2**m-1)**p)throw Error("Phase occupancy failed");
    const bound=p*(2**m+1)**(p-2);
    if(fullCheck&&(extra!==phaseSuccess-bothSuccess||extra>h1Pairs||h1Pairs>bound))throw Error("Adjacent-pair upper bound failed");
    seeds+=boundary;
    rows.push({p,m,h,seeds:boundary,isolated:phaseSuccess,all_words:fullCheck?bothSuccess:null,
               additional_adjacent_exceptions:fullCheck?extra:null,adjacent_exception_pairs:fullCheck?h1Pairs:null,
               isolated_exception_pairs:fullCheck?pulsePairs:null,adjacent_pair_bound:bound});
  }
  return {seed_windows:seeds,forced_word_seed_pairs:physicalWords,forced_ticks:checkedTicks,white_residue_memberships:phaseMemberships,rows};
}
console.log(JSON.stringify(audit(),null,2));
