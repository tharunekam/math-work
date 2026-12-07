
function independentFirst(ordinary,parentIndex) {
  function bitCount(mask){let result=0;for(;mask;mask&=mask-1)result++;return result;}
  const n=8,full=255,delta=34-ordinary.length,missing=56-ordinary.length;
  const pairs=[],triples=[];
  for(let mask=0;mask<=full;mask++){
    if(bitCount(mask)===2)pairs.push(mask);
    if(bitCount(mask)===3)triples.push(mask);
  }
  const parentSet=new Set(ordinary),rows=[];
  const degrees=Array.from({length:n},(_,i)=>ordinary.filter(t=>t&(1<<i)).length);
  const domains=Array.from({length:n},(_,vertex)=>{
    const conflict=ordinary.filter(t=>t&(1<<vertex)).map(t=>t^(1<<vertex));
    const list=[];
    for(let mask=0;mask<=full;mask++){
      if((mask&(1<<vertex))||conflict.some(pair=>(pair&mask)===pair))continue;
      const degree=bitCount(mask);list.push({mask,degree,forks:degree*(degree-1)/2});
    }
    return list;
  });
  const stats={parentIndex,ordinary:ordinary.length,rowNodes:0,orientations:0,choices:0,k4Free:0,profileCompatible:0};
  const children=[];
  function exactMarks(linkDegree,newDegree) {
    let marks=0;
    for(let special=0;special<8;special++){
      const q=linkDegree.map((d,j)=>d-3-(j===special?1:0));
      const v=newDegree.map((d,j)=>d-16+(j===special?1:0));
      let linkPossible=false,vertexPossible=false;
      for(let marked=0;marked<8;marked++){
        if(delta===1){
          const ab=q.map((value,j)=>value-(j===marked?1:0));
          if(ab.every(value=>value===0||value===1)&&ab.reduce((a,b)=>a+b,0)===2)linkPossible=true;
        }else{
          const total=q.map((value,j)=>value+(j===marked?1:0));
          if(total.every(value=>value>=0)&&total.reduce((a,b)=>a+b,0)===2)linkPossible=true;
        }
        const residual=v.map((value,j)=>value+(j===marked?1:0));
        if(residual.every(value=>value>=0)&&residual.reduce((a,b)=>a+b,0)===2-delta)vertexPossible=true;
      }
      if(linkPossible&&vertexPossible)marks|=1<<special;
    }
    return marks;
  }
  function attach() {
    stats.orientations++;
    for(const triple of triples){
      let forks=0;
      for(let bits=triple;bits;bits&=bits-1){
        const bit=bits&-bits,vertex=31-Math.clz32(bit),other=triple^bit;
        if((rows[vertex]&other)===other)forks++;
      }
      if(forks>1||parentSet.has(triple)===Boolean(forks))throw Error("parent partition");
    }
    for(let outgoing=0;outgoing<=full;outgoing++){
      const remaining=full^outgoing;
      for(let incoming=remaining;;incoming=(incoming-1)&remaining){
        let forks=bitCount(outgoing)*(bitCount(outgoing)-1)/2;
        for(let i=0;i<n;i++)if(incoming&(1<<i))forks+=bitCount(rows[i]);
        if(forks===15-delta){
          stats.choices++;
          const link=[];
          for(const pair of pairs){
            const low=pair&-pair,i=31-Math.clz32(low),j=31-Math.clz32(pair^low);
            const outFork=(outgoing&pair)===pair;
            const oldFork=((incoming&(1<<i))&&(rows[i]&(1<<j)))||((incoming&(1<<j))&&(rows[j]&(1<<i)));
            if(!outFork&&!oldFork)link.push(pair);
          }
          if(link.length!==13+delta)throw Error("first link size");
          const linkSet=new Set(link);
          const tetrahedron=ordinary.some(triple=>{
            let count=0;for(let bits=triple;bits;bits&=bits-1)if(linkSet.has(triple^(bits&-bits)))count++;
            return count===3;
          });
          if(!tetrahedron){
            stats.k4Free++;
            const linkDegree=Array.from({length:n},(_,i)=>link.filter(pair=>pair&(1<<i)).length);
            const newDegree=linkDegree.map((d,i)=>d+degrees[i]);
            const specials=exactMarks(linkDegree,newDegree);
            if(specials){
              stats.profileCompatible++;
              const child=ordinary.concat(link.map(pair=>pair|256));
              const childRows=rows.map((row,i)=>row|((incoming&(1<<i))?256:0)).concat([outgoing]);
              children.push({parentIndex,ordinary:child,rows:childRows,degrees:newDegree.concat([13+delta]),specials,delta});
            }
          }
        }
        if(incoming===0)break;
      }
    }
  }
  function visit(vertex,forks){
    stats.rowNodes++;
    if(vertex===n){if(forks===missing)attach();return;}
    let upper=forks,own=null;
    for(let i=vertex;i<n;i++){
      let blocked=0;for(let j=0;j<vertex;j++)if(rows[j]&(1<<i))blocked|=1<<j;
      const available=domains[i].filter(row=>!(row.mask&blocked));
      upper+=Math.max(...available.map(row=>row.forks));
      if(i===vertex)own=available;
    }
    if(upper<missing)return;
    for(const row of own){rows[vertex]=row.mask;visit(vertex+1,forks+row.forks);}
  }
  visit(0,0);
  return {stats,children};
}

module.exports={independentFirst};
