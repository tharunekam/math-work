export function augmentedWindmillPass(anchors,baseRows,newRows,start,end,slice,frames,limit=12000){
 const base=baseRows.map(r=>[BigInt('0x'+r[2]),r]),fresh=newRows.map(r=>[BigInt('0x'+r[2]),r]);
 const results=[];
 for(const [id,first,target] of anchors)if(id>=start&&id<end){
   const full=BigInt('0x'+target),added=fresh.filter(([m])=>!(m&~full)).map(x=>x[1]);if(!added.length)continue;
   const orig=base.filter(([m])=>!(m&~full)).map(x=>x[1]),input=orig.concat(added),closed=slice(input,518,limit);
   const novel=closed.rows.map((r,i)=>i>=orig.length&&i<input.length);
   for(let i=input.length;i<closed.rows.length;i++){const p=closed.rows[i][3];if(p[0]!=='slice')throw Error('bad slice');
     novel[i]=novel[p[1]]||novel[p[2]];}
   const found=frames(518,closed.rows,target,{rawLabels:true,keep:100000,requireKnown:i=>novel[i]});
   const needed=new Set;
   function provenance(i){if(i<0||needed.has(i))return;needed.add(i);const p=closed.rows[i][3];
     if(p[0]==='slice'){provenance(p[1]);provenance(p[2]);}}
   for(const h of [...found.holes,...found.complete])h.regions.forEach(provenance);
   results.push({id,raw:target,base:orig.length,new:added.length,sliced:closed.rows.length,slicingComplete:closed.complete,
     tagged:novel.filter(Boolean).length,statistics:found.stats,holes:found.holes,complete:found.complete,
     witnesses:[...needed].sort((a,b)=>a-b).map(i=>[i,...closed.rows[i]])});
 }
 return results;
}
