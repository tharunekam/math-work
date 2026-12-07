export function contactFlowCuts(model, compact) {
  const count = compact.variable.length;
  const bits = Array.from({length:count}, (_, i) => 1n << BigInt(i));
  const reach = bits.slice(), strict = Array(count).fill(0n);
  for (const [a,b] of compact.covers) reach[a] |= bits[b];
  for (const [a,b] of compact.strictEdges) {reach[a] |= bits[b];strict[a] |= bits[b];}
  for (let v=0;v<count;v++) for (let a=0;a<count;a++) {
    if (!(reach[a]&bits[v])) continue;
    if (strict[a]&bits[v]) strict[a] |= reach[v];
    strict[a] |= strict[v]; reach[a] |= reach[v];
  }
  const n = compact.rectangles.length, wall=n, width=n+1;
  const adjacency = [0,1].map(axis => {
    const offset=2*axis,cross=2-offset;
    const edges=Array.from({length:width},()=>[]);
    for (const sep of model.separators) {
      if(sep.axis!==axis) continue;
      const a=compact.rectangles[sep.before], b=compact.rectangles[sep.after];
      if ((strict[a[offset+1]] & bits[b[offset]]) ||
          (reach[a[cross+1]] & bits[b[cross]]) || (reach[b[cross+1]] & bits[a[cross]])) continue;
      edges[sep.before].push(sep.after);
    }
    for(let i=0;i<n;i++){
      const box=compact.rectangles[i];
      if (!(strict[compact.zero]&bits[box[offset]])) edges[wall].push(i);
      if (!(strict[box[offset+1]]&bits[compact.top])) edges[i].push(wall);
    }
    return edges;
  });
  function deficientSubset(edges, margins) {
    const start=2*width,end=start+1,size=end+1;
    const graph=Array.from({length:size},()=>[]);
    function connect(a,b,capacity){
      const forward={to:b,reverse:graph[b].length,capacity};
      const backward={to:a,reverse:graph[a].length,capacity:0};
      graph[a].push(forward);graph[b].push(backward);
    }
    const total=margins.reduce((s,x)=>s+x,0);
    for(let i=0;i<width;i++){
      connect(start,i,margins[i]);connect(width+i,end,margins[i]);
      for(const j of edges[i])connect(i,width+j,total+1);
    }
    let flow=0;
    while(true){
      const level=Array(size).fill(-1),queue=[start];level[start]=0;
      for(let h=0;h<queue.length;h++)for(const edge of graph[queue[h]]){
        if(edge.capacity>1e-7&&level[edge.to]<0){level[edge.to]=level[queue[h]]+1;queue.push(edge.to);}
      }
      if(level[end]<0) {
        if(total-flow<1e-5)return null;
        const subset=Array.from({length:width},(_,i)=>i).filter(i=>level[i]>=0);
        const neighbors=[...new Set(subset.flatMap(i=>edges[i]))].sort((a,b)=>a-b);
        const violation=subset.reduce((s,i)=>s+margins[i],0)-neighbors.reduce((s,i)=>s+margins[i],0);
        return violation>1e-5?{subset,neighbors,violation}:null;
      }
      const cursor=Array(size).fill(0);
      function send(node,amount){
        if(node===end)return amount;
        while(cursor[node]<graph[node].length){
          const edge=graph[node][cursor[node]];
          if(edge.capacity>1e-7&&level[edge.to]===level[node]+1){
            const delivered=send(edge.to,Math.min(amount,edge.capacity));
            if(delivered>1e-7){
              edge.capacity-=delivered;graph[edge.to][edge.reverse].capacity+=delivered;return delivered;
            }
          }
          cursor[node]++;
        }
        return 0;
      }
      while(true){const delivered=send(start,total);if(delivered<=1e-7)break;flow+=delivered;}
    }
  }
  function cut(axis, subset, neighbors) {
    const weights=Array(width).fill(0);
    for(const i of subset)weights[i]++;
    for(const i of neighbors)weights[i]--;
    const row=Array(compact.variables).fill(0);
    let constant=weights[wall]*compact.side;
    const cross=2-2*axis;
    for(let i=0;i<n;i++)for(const [group,sign] of [
      [compact.rectangles[i][cross+1],weights[i]],[compact.rectangles[i][cross],-weights[i]]]){
      if(group===compact.top)constant+=sign*compact.side;
      else if(group!==compact.zero)row[compact.variable[group]]+=sign;
    }
    return {axis,subset,neighbors,row,bound:-constant,key:axis+"|"+subset.join(",")};
  }
  function separate(point) {
    const value=group=>group===compact.zero?0:group===compact.top?compact.side:point[compact.variable[group]];
    const cuts=[];
    for(let axis=0;axis<2;axis++){
      const cross=2-2*axis;
      const margins=compact.rectangles.map(box=>Math.max(0,value(box[cross+1])-value(box[cross])));
      margins.push(compact.side);
      const failed=deficientSubset(adjacency[axis],margins);
      if(failed)cuts.push({...cut(axis,failed.subset,failed.neighbors),violation:failed.violation});
    }
    return cuts;
  }
  return {adjacency,separate,cut,deficientSubset};
}
