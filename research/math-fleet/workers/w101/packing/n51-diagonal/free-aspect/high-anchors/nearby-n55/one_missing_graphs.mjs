// Complete an observed near-packing's ordered horizontal or vertical contact graph.
// The graph solver reassigns all labels, both orientations, level coordinates
// and perpendicular placements. One inserted edge replaces the missing tile.
// Adjacent levels may optionally be identified when their original gap is small.
export function oneMissingGraphs(side,labels,tiles,axis,maximumJoinGap=0,maximumJoins=0){
 if(tiles.length!==labels.length-1)throw Error('exactly one absent tile required');
 const at=axis===0?1:2,span=axis===0?3:4;
 const levels=[...new Set([0,side,...tiles.flatMap(q=>[q[at],q[at]+q[span]])])].sort((a,b)=>a-b);
 const raw=tiles.map(q=>[levels.indexOf(q[at]),levels.indexOf(q[at]+q[span])]);
 const edgesToJoin=[];for(let i=1;i<levels.length;i++)if(levels[i]-levels[i-1]<=maximumJoinGap)edgesToJoin.push(i);
 const out=new Map();
 function consider(together){
  const map=[0];for(let i=1;i<levels.length;i++)map[i]=map[i-1]+(together.includes(i)?0:1);
  const top=map.at(-1),E=raw.map(([a,b])=>[map[a],map[b]]);if(E.some(([a,b])=>a===b))return;
  const incoming=new Uint8Array(top+1),outgoing=new Uint8Array(top+1),multi=new Map();
  for(const [u,v] of E){incoming[v]++;outgoing[u]++;const key=u+','+v;multi.set(key,1+(multi.get(key)??0));if(multi.get(key)>2)return;}
  const starts=[],ends=[];for(let k=0;k<top;k++)if(!outgoing[k])starts.push(k);for(let k=1;k<=top;k++)if(!incoming[k])ends.push(k);
  if(starts.length>1||ends.length>1)return;
  for(let u=0;u<top;u++)for(let v=u+1;v<=top;v++){
   if(starts.length&&u!==starts[0]||ends.length&&v!==ends[0]||multi.get(u+','+v)>=2)continue;
   const rows=E.concat([[u,v]]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
   const id=rows.map(q=>q.join(',')).join('/');if(!out.has(id))out.set(id,{v:top+1,edges:rows,inserted:[u,v],joined:together.slice()});
  }
 }
 function generate(start,chosen){consider(chosen);if(chosen.length===maximumJoins)return;
  for(let i=start;i<edgesToJoin.length;i++)generate(i+1,chosen.concat(edgesToJoin[i]));}
 generate(0,[]);return [...out.values()];
}
