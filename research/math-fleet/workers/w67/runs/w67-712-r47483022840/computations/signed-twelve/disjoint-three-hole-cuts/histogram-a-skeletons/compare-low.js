function compareIndependentLowRostersA(primaryGroups,independentRecords,filterMarked,markHigh,canonicalize){
 const groups=primaryGroups.map(item=>({isolates:item.isolates,representatives:independentRecords.filter(row=>row.isoT===item.isolates[0]&&row.isoQ===item.isolates[1]).map(row=>row.rows.join(","))}));
 const secondary=canonicalize(markHigh(filterMarked({isolates:groups})));
 const primary=canonicalize(primaryGroups);
 const splits=[];
 for(let g=0;g<primary.length;g++){
  const specific=primary[g],wide=secondary[g],keys=new Set(specific.keys),wideKeys=new Set(wide.keys);
  if(specific.keys.some(key=>!wideKeys.has(key)))throw Error("independent low roster omits primary case");
  let excess=0;
  for(const key of wide.keys)if(!keys.has(key)){
   const rows=key.split("|")[0].split(",").map(Number),[ic,iq]=specific.isolates;
   const degrees=[3,3,4,4,4,4],failed=rows.some((row,u)=>{
    let lowWeight=0,out=0;
    for(let v=0;v<6;v++){
     if(rows[v]>>u&1)lowWeight+=degrees[v]-1;
     if(row>>v&1)out++;
    }
    const iso=u<2?u<ic:u<2+iq,remainingIn=((iso?24:22)-degrees[u]*(degrees[u]-1)/2-lowWeight)/4;
    const remainingOut=degrees[u]-out;
    return remainingIn+remainingOut>6;
   });
   if(!failed)throw Error("extra independent case without capacity obstruction "+key);
   excess++;
  }
  splits.push({isolates:specific.isolates,primary:specific.keys.length,independent:wide.keys.length,additional_capacity_failures:excess});
 }
 return {independent_unmarked_records:independentRecords.length,matching_after_no_opposite_capacity:true,splits};
}
module.exports=compareIndependentLowRostersA;
