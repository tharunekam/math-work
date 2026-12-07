export function zeroChildren(graph,pivot){
 const n=graph.length,max=21,full=(1<<n)-1;
 const count=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
 const deg=graph.map(count),high=deg.reduce((m,d,i)=>m|(d>=4?1<<i:0),0);
 if(pivot>=n||pivot>=2&&(deg[0]<2||deg[1]<2))return false;const need=(pivot<2?2:3)-deg[pivot];if(need<=0)return false;
 let possible=full&~(3|1<<pivot|graph[pivot]);
 for(let i=2;i<n;i++)if(deg[i]>=3&&(graph[i]&(3|high)))possible&=~(1<<i);
 function prune(g,targets,past=null){function walk(v,used,left){let candidates=g[v]&~used;if(v===pivot&&past!==null)candidates&=past;
  if(left===1){targets&=~candidates;return;}while(candidates&&targets){const flag=candidates&-candidates;candidates^=flag;walk(31-Math.clz32(flag),used|flag,left-1);}}
  for(const d of [3,7,15])if(targets)walk(pivot,1<<pivot,d);return targets;
 }
 possible=prune(graph,possible);if(count(possible)+max-n<need)return true;
 function any(g,pending,left,past){if(left<=max-n)return true;
  while(pending){const flag=pending&-pending,w=31-Math.clz32(flag);pending^=flag;if(past&&!prune(g,flag,past))continue;
   const next=g.slice();next[pivot]|=flag;next[w]|=1<<pivot;if(any(next,pending,left-1,past|flag))return true;}
  return false;
 }
 return !any(graph,possible,need,0);
}

export function minimizeTerminal(graph,pivot,zero,seed){
 const g=graph.slice(),edges=[];let state=seed>>>0;const next=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state;};
 for(let i=2;i<g.length;i++)for(let j=2;j<i;j++)if(g[i]&(1<<j))edges.push([i,j,next()]);
 edges.sort((a,b)=>a[2]-b[2]);let removed=0;
 for(const [i,j]of edges){g[i]^=1<<j;g[j]^=1<<i;if(zero(g,pivot))removed++;else{g[i]^=1<<j;g[j]^=1<<i;}}
 return {g,removed,pivot};
}

export function parityClosure(g){
 const n=g.length;if(n!==21)return null;
 const pop=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0xf0f0f0f)*0x1010101)>>>24;};
 const ds=g.map(pop);if(ds.some(d=>d>=4))return null;
 const pinned=g[0]|g[1]|3,full=(1<<n)-1;
 const saturated=ds.reduce((m,d,i)=>m|((i<2&&d>=2||((pinned&(1<<i))&&d>=3))?1<<i:0),0);
 let checks=0;
 for(let u=2;u<n;u++)if(!(pinned&(1<<u))){
  let targets=full&~(g[u]|(1<<u)|saturated);
  function dfs(v,used,left){checks++;let row=g[v]&~used;if(left===1){targets&=~row;return;}while(row&&targets){const bit=row&-row;row^=bit;dfs(31-Math.clz32(bit),used|bit,left-1);}}
  for(const depth of [3,7,15])if(ds[u]+pop(targets)>=4)dfs(u,1<<u,depth);
  if(ds[u]+pop(targets)>=4)return null;
 }
 return {checks};
}
