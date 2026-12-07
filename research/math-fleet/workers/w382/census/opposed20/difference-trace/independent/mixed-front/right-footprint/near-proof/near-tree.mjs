export function nearCover(chosen,bound){
  const edges=[];
  for(let a=0;a<22;a++)for(let d=1;a+3*d<22;d++)edges.push(2**a|2**(a+d)|2**(a+2*d)|2**(a+3*d));
  const geo=edges.length;
  edges.push(...chosen.map(x=>x.mask));
  const pop=n=>{let k=0;for(;n;n&=n-1)k++;return k;};
  let nodes=0,units=0,packed=0;
  function visit(on,live,available){
    nodes++;
    const reduce=[], unitBits=new Set();
    for(const i of available){
      const e=edges[i],r=e&~on;
      if(!r) return {conflict:i};
      if(!(r&(r-1))&&!unitBits.has(r)){unitBits.add(r);reduce.push([i,31-Math.clz32(r)]);}
    }
    for(const [,j] of reduce)live&=~(2**j);
    units+=reduce.length;
    const records=available.filter(i=>!(edges[i]&~live)).map(i=>[i,edges[i]&~on]);
    records.sort((a,b)=>pop(a[1])-pop(b[1]));
    let gap=pop(live)-bound,used=0;const pack=[],votes=new Uint32Array(22);
    if(gap>0)for(const [i,r] of records){
      if(!(r&used)){used|=r;pack.push(i);if(--gap<=0)break;}
      const size=pop(r),weight=size===2?256:size===3?32:size===4?8:1;
      for(let q=r;q;q&=q-1)votes[31-Math.clz32(q&-q)]+=weight;
    }
    if(gap<=0){packed+=pack.length;return {reduce,pack};}
    const passing=records.map(x=>x[0]);let best=-1;
    for(let v=live&~on;v;v&=v-1){const j=31-Math.clz32(v&-v);if(best<0||votes[j]>votes[best])best=j;}
    if(best<0)throw Error('unrouted high mask');
    const bit=2**best;
    return {reduce,site:best,no:visit(on,live^bit,passing.filter(i=>!(edges[i]&bit))),
      yes:visit(on|bit,live,passing)};
  }
  const tree=visit(0,(1<<22)-1,edges.map((_,i)=>i));
  return {tree,edges,geo,nodes,units,packed};
}