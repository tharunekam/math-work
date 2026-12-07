
function independentlyVerifyPerfectMatchingHighParent(record,ordinary) {
  function pop(mask){let n=0;for(;mask;mask&=mask-1)n++;return n;}
  const rows=record.rows,iso=record.iso,full=1023;
  const oldDegree=Array.from({length:10},(_,v)=>ordinary.filter(t=>t&(1<<v)).length);
  const outDegree=rows.map(pop),size=Array.from({length:1024},(_,mask)=>pop(mask));
  const stats={index:record.index,incoming:0,arcCompatible:0,ioChoices:0,forkCompatible:0,degreeCompatible:0,tetrahedronRejected:0};
  const holes=new Set(record.holes);
  const triples=[],fourSets=[];
  for(let mask=0;mask<2048;mask++){const count=pop(mask);if(count===3)triples.push(mask);if(count===4)fourSets.push(mask);}
  for(let incoming=0;incoming<=full;incoming++) {
    stats.incoming++;
    if(outDegree.some((d,v)=>(incoming&(1<<v))&&d>=6))continue;
    stats.arcCompatible++;
    let incomingForks=0;
    for(let v=0;v<10;v++)if(incoming&(1<<v))incomingForks+=outDegree[v];
    const baseLink=Array(10).fill(9);
    for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){
      if(((incoming&(1<<i))&&(rows[i]&(1<<j)))||((incoming&(1<<j))&&(rows[j]&(1<<i)))){baseLink[i]--;baseLink[j]--;}
    }
    const available=full^incoming;
    for(let outgoing=available;;outgoing=(outgoing-1)&available){
      stats.ioChoices++;
      const count=size[outgoing];
      if(count<=6&&incomingForks+count*(count-1)/2===21){
        stats.forkCompatible++;
        const linkDegree=baseLink.map((d,v)=>d-((outgoing&(1<<v))?count-1:0));
        if(linkDegree.every((d,v)=>d<=(v===iso?8:6)&&oldDegree[v]+d>=(v===iso?24:26))){
          stats.degreeCompatible++;
          const childRows=rows.map((row,v)=>row|((incoming&(1<<v))?1024:0)).concat([outgoing]);
          const child=[],degrees=Array(11).fill(0);
          for(const triple of triples){
            if(holes.has(triple))continue;
            let fork=false;
            for(let bits=triple;bits;bits&=bits-1){
              const bit=bits&-bits,v=31-Math.clz32(bit),other=triple^bit;
              if((childRows[v]&other)===other)fork=true;
            }
            if(!fork){
              child.push(triple);
              for(let bits=triple;bits;bits&=bits-1)degrees[31-Math.clz32(bits&-bits)]++;
            }
          }
          if(child.length!==96||degrees[10]!==24)throw Error("restored edge/degree count");
          if(degrees.some((d,v)=>v<10&&d!==oldDegree[v]+linkDegree[v]))throw Error("independent degree mismatch");
          const childSet=new Set(child);
          const tetrahedron=fourSets.find(mask=>{
            let edges=0;
            for(let bits=mask;bits;bits&=bits-1)if(childSet.has(mask^(bits&-bits)))edges++;
            return edges===4;
          });
          if(tetrahedron===undefined)throw Error("surviving E96 marked lift");
          stats.tetrahedronRejected++;
        }
      }
      if(outgoing===0)break;
    }
  }
  return stats;
}



module.exports=independentlyVerifyPerfectMatchingHighParent;
