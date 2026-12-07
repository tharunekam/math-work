export function replayFreeOrder(side, labels, separators, result) {
  const n=labels.length, missing=n-1;
  const rows=new Map(result.records.map(record=>[JSON.stringify(record.trail),record]));
  const pending=new Set(result.pending.map(trail=>JSON.stringify(trail)));
  if(rows.size!==result.records.length)throw new Error("repeated search node");
  let forcedCount=0, branchCount=0, certifiedAlternatives=0, paths=0, cycles=0;
  const support=new Map();
  function contradiction(decisions) {
    const edges=[[],[]];
    for(let index=0;index<separators.length;index++){
      const s=separators[index];edges[s.axis].push([s.before,s.after,index]);
    }
    for(const [tile,face] of decisions){
      const a=face%2?tile:missing,b=face%2?missing:tile;
      edges[face>>1].push([a,b,-1]);
    }
    for(let axis=0;axis<2;axis++){
      const incoming=Array.from({length:n},()=>[]),outgoing=Array.from({length:n},()=>[]),indegree=Array(n).fill(0);
      for(const [a,b,source] of edges[axis]){incoming[b].push([a,source]);outgoing[a].push(b);indegree[b]++;}
      const stack=[];for(let v=0;v<n;v++)if(indegree[v]===0)stack.push(v);
      const extent=Array(n).fill(0),previous=Array(n).fill(null);
      let visited=0;
      while(stack.length){
        const v=stack.pop();visited++;
        let longest=0;
        for(const [a,source] of incoming[v])if(extent[a]>longest){longest=extent[a];previous[v]=[a,source];}
        extent[v]=longest+labels[v];
        if(extent[v]>side){
          const sources=[];
          for(let node=v;previous[node];){
            const [p,source]=previous[node];if(source>=0)sources.push(source);node=p;
          }
          return {kind:"path",sources};
        }
        for(const next of outgoing[v])if(--indegree[next]===0)stack.push(next);
      }
      if(visited<n){
        const color=Array(n).fill(0),parents=Array(n).fill(null);
        let found=null;
        function visit(v){
          color[v]=1;
          for(const [p,source] of incoming[v]){
            if(color[p]===0){parents[p]=[v,source];visit(p);if(found)return;}
            else if(color[p]===1){
              const sources=source<0?[]:[source];
              let node=v;while(node!==p){const [next,src]=parents[node];if(src>=0)sources.push(src);node=next;}
              found=sources;return;
            }
          }
          color[v]=2;
        }
        for(let i=0;i<n&&!found;i++)if(!color[i])visit(i);
        if(!found)throw new Error("cyclic graph lacked independently extracted cycle");
        return {kind:"cycle",sources:found};
      }
    }
    return null;
  }
  function confirm(choice) {
    const proof=contradiction(choice);if(!proof)throw new Error("unjustified omitted direction");
    certifiedAlternatives++;if(proof.kind==="cycle")cycles++;else paths++;
    for(const source of proof.sources)support.set(source,(support.get(source)||0)+1);
  }
  const seen=new Set();
  function traverse(trail){
    const key=JSON.stringify(trail);if(pending.has(key))return;
    const row=rows.get(key);if(!row||seen.has(key))throw new Error("broken search-tree transition");
    seen.add(key);const choices=trail.slice();
    for(const [tile,face] of row.forced||[]){
      for(let other=0;other<4;other++)if(other!==face)confirm([...choices,[tile,other]]);
      choices.push([tile,face]);forcedCount++;
    }
    if(row.status==="split_missing_order"){
      for(let face=0;face<4;face++)if(!row.allowed.includes(face))confirm([...choices,[row.tile,face]]);
      for(const face of row.allowed)traverse([...choices,[row.tile,face]]);
      branchCount++;return;
    }
    if(row.status==="no_missing_order"){
      for(let face=0;face<4;face++)confirm([...choices,[row.tile,face]]);
      return;
    }
    if(row.status==="minimum_path"||row.status==="directed_cycle"){confirm(choices);return;}
    if(row.status==="packing")return;
    throw new Error("separate verifier required for leaf "+row.status);
  }
  traverse([]);
  if(seen.size!==rows.size)throw new Error("unreachable recorded nodes");
  return {nodes:seen.size,forcedCount,branchCount,certifiedAlternatives,paths,cycles,
    support:[...support].sort((a,b)=>b[1]-a[1]||a[0]-b[0]).map(([source,uses])=>({source,...separators[source],uses}))};
}
