// Cluster consecutive observed coordinate levels before inserting one missing
// rectangle edge. Each unfilled incoming or outgoing level requires that edge.
// A cluster containing both ends of any tile would force zero size and is forbidden.
export function scanClusteredGraphs(side,tiles,axis,widthLimit,joinLimit,cap,visit){
 const at=axis===0?1:2,span=axis===0?3:4,levels=[...new Set([0,side,...tiles.flatMap(t=>[t[at],t[at]+t[span]])])].sort((a,b)=>a-b);
 const m=levels.length,raw=tiles.map(t=>[levels.indexOf(t[at]),levels.indexOf(t[at]+t[span])]);
 const ins=Array(m).fill(0),outs=Array(m).fill(0),map=Array(m).fill(0);
 for(const [a,b]of raw){outs[a]++;ins[b]++;}
 let leaves=0,generated=0,capped=false,solved=false;
 function expand(start,clusters,lost,needStart,needEnd){
  if(capped||solved)return;
  if(start===m){leaves++;const E=raw.map(([a,b])=>[map[a],map[b]]),pairs=new Map();
   for(const [a,b]of E){const k=a*64+b,old=pairs.get(k)??0;if(old===2)return;pairs.set(k,old+1);}
   const top=clusters-1;
   for(let u=0;u<top;u++)for(let v=u+1;v<=top;v++){
    if(needStart>=0&&u!==needStart||needEnd>=0&&v!==needEnd||pairs.get(u*64+v)>=2)continue;
    if(generated>=cap){capped=true;return;}generated++;
    const edges=E.concat([[u,v]]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    if(visit({v:clusters,edges,insert:[u,v],levels:levels.map((y,i)=>[y,map[i]])})){solved=true;return;}
   }return;
  }
  let nIn=0,nOut=0;
  for(let last=start;last<m&&levels[last]-levels[start]<=widthLimit&&lost+last-start<=joinLimit;last++){
   if(raw.some(([a,b])=>a>=start&&b<=last))break;
   map[last]=clusters;nIn+=ins[last];nOut+=outs[last];
   if(start>0&&!nIn&&needEnd>=0||last<m-1&&!nOut&&needStart>=0)continue;
   expand(last+1,clusters+1,lost+last-start,last<m-1&&!nOut?clusters:needStart,start>0&&!nIn?clusters:needEnd);
   if(capped||solved)return;
  }
 }
 expand(0,0,0,-1,-1);return {levels:m,leaves,generated,capped,solved};
}
