
function bruteSecond(first) {
  function pop(mask){let n=0;for(;mask;mask&=mask-1)n++;return n;}
  const full=511,rows=first.rows,oldSet=new Set(first.ordinary);
  const triples=[];
  for(let t=0;t<1024;t++)if(pop(t)===3)triples.push(t);
  const quadruples=[];
  for(let t=0;t<1024;t++)if(pop(t)===4)quadruples.push(t);
  const stats={assignments:0,forkCountCompatible:0,degreeCompatible:0,k4Free:0};
  const witnesses=[];
  for(let incoming=0;incoming<=full;incoming++) {
    const available=full^incoming;
    for(let outgoing=available;;outgoing=(outgoing-1)&available) {
      stats.assignments++;
      const lifted=rows.map((row,i)=>row|((incoming&(1<<i))?512:0)).concat([outgoing]);
      let newForks=pop(outgoing)*(pop(outgoing)-1)/2;
      for(let i=0;i<9;i++)if(incoming&(1<<i))newForks+=pop(rows[i]);
      if(newForks===16) {
        stats.forkCountCompatible++;
        const edges=[],degrees=Array(10).fill(0);
        for(const triple of triples) {
          let fork=false;
          for(let bits=triple;bits;bits&=bits-1) {
            const bit=bits&-bits,i=31-Math.clz32(bit),other=triple^bit;
            if((lifted[i]&other)===other)fork=true;
          }
          if(!fork) {
            edges.push(triple);
            for(let bits=triple;bits;bits&=bits-1)degrees[31-Math.clz32(bits&-bits)]++;
          }
        }
        if(edges.length!==67)throw Error("ordinary edge count");
        const special=degrees.findIndex(degree=>degree===21);
        if(special>=0&&(first.specials&(1<<special))&&degrees.every((degree,i)=>degree===20+(i===special?1:0))) {
          stats.degreeCompatible++;
          const set=new Set(edges);
          const tetrahedron=quadruples.some(q=>{
            let ordinary=0;
            for(let bits=q;bits;bits&=bits-1)if(set.has(q^(bits&-bits)))ordinary++;
            return ordinary===4;
          });
          if(!tetrahedron){stats.k4Free++;witnesses.push({rows:lifted,ordinary:edges,degrees,special});}
        }
      }
      if(outgoing===0)break;
    }
  }
  return {stats,witnesses};
}

module.exports={bruteSecond};
