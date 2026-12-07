export async function inventorySlice(inputTemplates,targets,advertised,seedHistory,{start=0,end=inputTemplates.length,save=()=>{}}={}) {
  const owners=Array(1+Math.max(...targets.map(t=>t.n))).fill(0n),whole=new Map();
  targets.forEach((t,i)=>{const m=BigInt('0x'+t.complement);whole.set(t.complement,t.side);for(let q=m;q;q&=q-1n)owners[(q&-q).toString(2).length]|=1n<<BigInt(i);});
  const allowed=Array.from({length:owners.length-1},(_,i)=>i+1).filter(k=>owners[k]),limit=Math.max(...targets.map(t=>t.side)),keys=seedHistory,stats=[],newSquares=[],witnesses=[];
  for(let lo=0;lo<end;lo+=8){const recipes=[];
    for(let i=lo;i<Math.min(lo+8,end);i++){const {tiles,name}=inputTemplates[i],r=advertised(tiles,allowed,limit,false,owners);let count=0;
      for(let v of r.rectangles){const [u,w,h]=v.key.split('/');
        if(+u===+w&&whole.get(h)===+u)witnesses.push([i,v.key,v.geometry]);
        if(keys.has(v.key))continue;keys.add(v.key);count++;
        if(+u===+w)newSquares.push([v.key,i,v.orientations,v.pinWidth]);
        if(i>=start)recipes.push([v.key,i,...v.orientations,v.pinWidth,...v.geometry.slice(0,2)]);
      }
      stats.push([i,name,r.testing,r.integral,r.physical,r.rectangles.length,count]);
    }
    await save(lo,recipes,stats.slice(lo),newSquares,witnesses);
  }
  return {stats,newSquares,witnesses};
}
