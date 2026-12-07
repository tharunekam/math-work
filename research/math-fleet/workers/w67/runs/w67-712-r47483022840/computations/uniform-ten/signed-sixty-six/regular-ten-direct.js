
function exactRegularE67(ordinary,rows){
  function pop(m){let n=0;for(;m;m&=m-1)n++;return n;}
  const size=Array.from({length:512},(_,m)=>pop(m)),triples=[],quadruples=[];
  for(let m=0;m<1024;m++){const s=pop(m);if(s===3)triples.push(m);if(s===4)quadruples.push(m);}
  const oldDegrees=Array.from({length:9},(_,i)=>ordinary.filter(t=>t&(1<<i)).length);
  const stats={allIncomingOutgoing:0,forkCompatible:0,degreeCompatible:0,tetrahedronRejected:0},witnesses=[];
  for(let incoming=0;incoming<512;incoming++){
    let oldForks=0;
    for(let i=0;i<9;i++)if(incoming&(1<<i))oldForks+=size[rows[i]];
    const linkDegree=Array(9).fill(8);
    for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){
      if(((incoming&(1<<i))&&(rows[i]&(1<<j)))||((incoming&(1<<j))&&(rows[j]&(1<<i)))){linkDegree[i]--;linkDegree[j]--;}
    }
    const remaining=511^incoming;
    for(let outgoing=remaining;;outgoing=(outgoing-1)&remaining){
      stats.allIncomingOutgoing++;
      const k=size[outgoing];
      if(oldForks+k*(k-1)/2===16){
        stats.forkCompatible++;
        const degrees=oldDegrees.map((d,v)=>d+linkDegree[v]-((outgoing&(1<<v))?k-1:0));
        if(degrees.every(d=>d===20||d===21)&&degrees.filter(d=>d===21).length===1){
          stats.degreeCompatible++;
          const lifted=rows.map((r,v)=>r|((incoming&(1<<v))?512:0)).concat([outgoing]);
          const child=[];
          for(const triple of triples){
            let fork=false;
            for(let bits=triple;bits;bits&=bits-1){
              const bit=bits&-bits,v=31-Math.clz32(bit),other=triple^bit;
              if((lifted[v]&other)===other)fork=true;
            }
            if(!fork)child.push(triple);
          }
          if(child.length!==67)throw Error("direct E67 reconstruction");
          const set=new Set(child);
          const tetrahedron=quadruples.some(mask=>{
            let count=0;
            for(let bits=mask;bits;bits&=bits-1)if(set.has(mask^(bits&-bits)))count++;
            return count===4;
          });
          if(tetrahedron)stats.tetrahedronRejected++;
          else witnesses.push({ordinary:child,rows:lifted});
        }
      }
      if(!outgoing)break;
    }
  }
  return {stats,witnesses};
}

module.exports={exactRegularE67};
