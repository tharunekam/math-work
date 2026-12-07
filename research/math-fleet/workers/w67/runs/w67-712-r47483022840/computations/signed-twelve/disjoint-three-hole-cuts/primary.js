
function popcount(mask){let n=0;for(;mask;mask&=mask-1)n++;return n;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function makeData(ordinary,rows){
  const n=rows.length;
  return {
    ordinary,rows,n,triples:ordinary.map(vertices),
    degrees:Array.from({length:n},(_,v)=>ordinary.filter(t=>t&(1<<v)).length),
    incoming:Array.from({length:n},(_,v)=>rows.reduce((mask,row,i)=>mask|((row&(1<<v))?(1<<i):0),0)),
    outdegrees:rows.map(popcount)
  };
}
function coveredPairs(data,incoming){
  return data.rows.map((row,i)=>(data.incoming[i]&incoming)|((incoming&(1<<i))?row:0));
}
function hitsEveryTriangle(data,covered,outgoing){
  for(const [a,b,c] of data.triples){
    if((covered[a]&((1<<b)|(1<<c)))||(covered[b]&(1<<c)))continue;
    const triple=(1<<a)|(1<<b)|(1<<c);
    if(popcount(outgoing&triple)>=2)continue;
    return false;
  }
  return true;
}
function extendRows(data,incoming,outgoing,covered){
  const ordinary=data.ordinary.slice(),bit=1<<data.n;
  for(let i=0;i<data.n;i++)for(let j=i+1;j<data.n;j++){
    if((covered[i]&(1<<j))||((outgoing&(1<<i))&&(outgoing&(1<<j))))continue;
    ordinary.push(bit|(1<<i)|(1<<j));
  }
  const rows=data.rows.map((row,i)=>row|((incoming&(1<<i))?bit:0)).concat([outgoing]);
  return makeData(ordinary,rows);
}
function restoreLast(first,iso,firstLinkDegrees,stats){
  const n=11,full=2047,limit=first.rows.map((_,v)=>v===iso||v===10?6:5);
  const finalDegrees=first.rows.map((_,v)=>v===iso||v===10?31:32);
  const requiredLink=first.degrees.map((degree,v)=>finalDegrees[v]-degree);
  if(requiredLink[10]!==7||requiredLink.some((d,v)=>d<0||d>(v===iso||v===10?7:6)))return null;
  for(let incoming=0;incoming<=full;incoming++){
    stats.lastIncoming++;
    if(first.outdegrees.some((degree,v)=>(incoming&(1<<v))&&degree>=limit[v]))continue;
    const covered=coveredPairs(first,incoming);
    let outgoing=0,remainder=-1,bad=false;
    for(let v=0;v<n;v++){
      const extra=n-1-requiredLink[v]-popcount(covered[v]);
      if(extra<0){bad=true;break;}
      if(extra>0){
        outgoing|=1<<v;
        if(remainder<0)remainder=extra;
        else if(remainder!==extra){bad=true;break;}
      }
    }
    if(bad)continue;
    const choices=[];
    if(outgoing){
      if((outgoing&incoming)||popcount(outgoing)>6||popcount(outgoing)-1!==remainder)continue;
      choices.push(outgoing);
    }else{
      choices.push(0);
      for(let bits=full^incoming;bits;bits&=bits-1)choices.push(bits&-bits);
    }
    for(const out of choices){
      stats.lastDegreeCompatible++;
      let pairCaps=true;
      for(let v=0;v<10;v++){
        const ordinaryPair=!(covered[v]&(1<<10))&&!((out&(1<<v))&&(out&(1<<10)));
        if(firstLinkDegrees[v]+(ordinaryPair?1:0)>(v===iso?7:6)){pairCaps=false;break;}
      }
      if(!pairCaps)continue;
      stats.lastPairCompatible++;
      if(!hitsEveryTriangle(first,covered,out))continue;
      stats.lastK4Free++;
      const final=extendRows(first,incoming,out,covered);
      if(final.ordinary.length!==127)throw Error("last edge count");
      for(let v=0;v<12;v++)if(final.degrees[v]!==((v===iso||v>=10)?31:32))throw Error("last degree count");
      return {ordinary:final.ordinary,rows:final.rows,iso};
    }
  }
  return null;
}
function runHighParent(record,ordinary){
  const data=makeData(ordinary,record.rows),iso=record.iso,full=1023;
  const stats={index:record.index,orientations:1,incoming:0,forkCompatible:0,degreeCompatible:0,k4Free:0,lastIncoming:0,lastDegreeCompatible:0,lastPairCompatible:0,lastK4Free:0};
  const limit=data.rows.map((_,v)=>v===iso?6:5),sumDegrees=new Uint16Array(1024);
  for(let mask=1;mask<=full;mask++){const bit=mask&-mask;sumDegrees[mask]=sumDegrees[mask^bit]+data.outdegrees[31-Math.clz32(bit)];}
  for(let incoming=0;incoming<=full;incoming++){
    stats.incoming++;
    if(data.outdegrees.some((degree,v)=>(incoming&(1<<v))&&degree>=limit[v]))continue;
    const missing=21-sumDegrees[incoming];
    if(missing<0)continue;
    const covered=coveredPairs(data,incoming),coveredDegree=covered.map(popcount);
    for(let k=0;k<=6;k++){
      if(k*(k-1)/2!==missing)continue;
      stats.forkCompatible++;
      let required=0,allowed=full^incoming,bad=false;
      for(let v=0;v<10;v++){
        const lower=Math.max(0,(v===iso?24:26)-data.degrees[v]),upper=v===iso?7:6;
        const without=9-coveredDegree[v],withRow=without-(k-1);
        const mayOmit=without>=lower&&without<=upper;
        const mayInclude=withRow>=lower&&withRow<=upper&&!(incoming&(1<<v));
        if(!mayOmit&&!mayInclude){bad=true;break;}
        if(!mayOmit)required|=1<<v;
        if(!mayInclude)allowed&=~(1<<v);
      }
      if(bad||popcount(required)>k||(required&~allowed))continue;
      const optional=allowed^required;
      for(let subset=optional;;subset=(subset-1)&optional){
        const outgoing=required|subset;
        if(popcount(outgoing)===k){
          stats.degreeCompatible++;
          if(hitsEveryTriangle(data,covered,outgoing)){
            stats.k4Free++;
            const first=extendRows(data,incoming,outgoing,covered);
            if(first.ordinary.length!==96)throw Error("first edge count");
            const linkDegrees=first.degrees.slice(0,10).map((d,v)=>d-data.degrees[v]);
            const witness=restoreLast(first,iso,linkDegrees,stats);
            if(witness)return {stats,witness};
          }
        }
        if(subset===0)break;
      }
    }
  }
  return {stats,witness:null};
}

module.exports={runHighParent};
