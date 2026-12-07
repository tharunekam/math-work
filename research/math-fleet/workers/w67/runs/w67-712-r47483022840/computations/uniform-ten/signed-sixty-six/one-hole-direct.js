
function independentHoleLifts(ordinary,rows,newHoles) {
  function pop(mask){let count=0;for(;mask;mask&=mask-1)count++;return count;}
  const n=9,full=511,count=Array.from({length:512},(_,m)=>pop(m));
  const oldTriangles=ordinary.map(mask=>{
    const vertices=[];for(let bits=mask;bits;bits&=bits-1)vertices.push(31-Math.clz32(bits&-bits));
    return {mask,vertices};
  });
  const need=36-(69-ordinary.length)-newHoles;
  const stats={allIncomingOutgoing:0,qualified:0,rejected:0,minimumBad:1000};
  for(let incoming=0;incoming<=full;incoming++){
    const covered=Array(9).fill(0);let forks=0;
    for(let i=0;i<9;i++)if(incoming&(1<<i)){
      forks+=count[rows[i]];
      for(let bits=rows[i];bits;bits&=bits-1){
        const bit=bits&-bits,j=31-Math.clz32(bit);covered[i]|=bit;covered[j]|=1<<i;
      }
    }
    const available=full^incoming;
    for(let outgoing=available;;outgoing=(outgoing-1)&available){
      stats.allIncomingOutgoing++;
      if(forks+count[outgoing]*(count[outgoing]-1)/2===need){
        stats.qualified++;
        let allVertices=full,bad=0;
        for(const {mask,vertices:[a,b,c]}of oldTriangles){
          if((covered[a]&((1<<b)|(1<<c)))||(covered[b]&(1<<c))||count[outgoing&mask]>=2)continue;
          allVertices&=mask;bad++;
        }
        if(!bad||(newHoles===1&&count[allVertices]>=2))throw Error("surviving E69/H1 extension");
        stats.minimumBad=Math.min(stats.minimumBad,bad);stats.rejected++;
      }
      if(!outgoing)break;
    }
  }
  return stats;
}

module.exports={independentHoleLifts};
