function replayNecessaryRowDomains(packet){
  function size(mask){let result=0;for(let v=0;v<13;v++)if((mask&(1<<v))!==0)result++;return result;}
  const n=13,pairIndex=Array.from({length:n},()=>Array(n).fill(-1)),pairs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pairIndex[i][j]=pairIndex[j][i]=pairs.length;pairs.push([i,j]);}
  const h=Array.from({length:n},(_,i)=>packet.holes.filter(hole=>(hole&(1<<i))!==0).length);
  const upper=pairs.map(([i,j],index)=>11-packet.pair_signed_lower[index]-2*packet.holes.filter(hole=>(hole&(1<<i))&&(hole&(1<<j))).length);
  const generated=[],checks=[];
  for(let u=0;u<n;u++){
    const others=Array.from({length:n},(_,i)=>i).filter(v=>v!==u),list=[];
    for(let code=0;code<4096;code++){
      let mask=0;for(let bit=0;bit<12;bit++)if(code&(1<<bit))mask|=1<<others[bit];
      const d=size(mask),destinations=others.filter(v=>(mask&(1<<v))!==0);
      if(d>7||d*(d-1)/2>66-packet.signed_degrees[u]-2*h[u])continue;
      if(u!==12&&size(mask&4095)>5)continue;
      if(packet.normalized_zero_profile===12&&u!==12&&size(mask&4095)===0)continue;
      if(packet.holes.some(hole=>(hole&(1<<u))&&size(hole&mask)>=2))continue;
      if(destinations.some(v=>upper[pairIndex[u][v]]<d-1))continue;
      let pairAllowed=true;
      for(let a=0;a<destinations.length;a++)for(let b=a+1;b<destinations.length;b++)
        if(upper[pairIndex[destinations[a]][destinations[b]]]<1)pairAllowed=false;
      if(pairAllowed)list.push(mask);
    }
    list.sort((a,b)=>a-b);
    const supplied=packet.outgoing_masks[u].slice().sort((a,b)=>a-b);
    if(JSON.stringify(list)!==JSON.stringify(supplied))throw Error("row-domain mismatch at "+u);
    generated.push(list);
    checks.push({centre:u,count:list.length});
  }
  return {candidate_masks:53248,all_thirteen_domains_match:true,checks};
}
console.log(JSON.stringify(replayNecessaryRowDomains(require("./domains-7210.json")),null,2));
