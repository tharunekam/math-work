function enumerateLeftFibre(rightWord, minimum, capacities) {
  const blockedAt=Array.from({length:45},()=>[]);
  const right=BigInt(rightWord);
  let progressionCount=0;
  for(let start=0;start<90;start++){
    for(let difference=1;start+3*difference<90;difference++){
      const sites=[start,start+difference,start+2*difference,start+3*difference];
      if(sites.some(p=>p>=45 && (right&(1n<<BigInt(p-45)))===0n))continue;
      const left=sites.filter(p=>p<45);
      if(!left.length)throw Error("The supplied right mask contains a progression");
      const last=left.pop();
      let low=0,high=0;
      for(const p of left){if(p<30)low|=1<<p;else high|=1<<(p-30);}
      blockedAt[last].push([low,high]);
      progressionCount++;
    }
  }
  let nodes=0,pruned=0,geometricRejections=0;
  const words=[];
  function visit(site,low,high,population){
    nodes++;
    if(population+capacities[45-site]<minimum){pruned++;return;}
    if(site===45){
      words.push({word:low+2**30*high,population});
      return;
    }
    visit(site+1,low,high,population);
    if(blockedAt[site].some(([a,b])=>(a&low)===a&&(b&high)===b)){
      geometricRejections++;
      return;
    }
    if(site<30)visit(site+1,low|(1<<site),high,population+1);
    else visit(site+1,low,high|(1<<(site-30)),population+1);
  }
  visit(0,0,0,0);
  words.sort((a,b)=>a.word-b.word);
  for(const row of words){
    const board=BigInt(row.word)|(right<<45n);
    for(let d=1n;d<=29n;d++)if(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)))
      throw Error("Independent bit scan rejects a listed board");
    if(BigInt(row.word).toString(2).replace(/0/g,"").length!==row.population)
      throw Error("Mismatched population");
  }
  return {right_word:Number(right),minimum,nodes,pruned,geometric_rejections:geometricRejections,
    progression_count:progressionCount,words};
}
const caps=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24];
for (const right of [32588899680539,23779921756443]) {
  console.log(JSON.stringify(enumerateLeftFibre(right,19,caps)));
}
