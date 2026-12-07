/** Cross sections through one large physical panel. Sample parallel lines
 * one maximal raw side apart. A raw rectangle intersects at most one
 * sampled parallel line. A rectangle disjoint from the large panel
 * cannot meet both a horizontal and a vertical sampled segment. */
function bandPatterns(labels,maxWidth) {
  if(labels.length>30)throw Error('Raw mask exceeds 30 bits');
  const patterns=Array.from({length:maxWidth+1},()=>[]);
  function dfs(start,sum,count,mask) {
    if(mask)for(let w=sum;w<=Math.min(maxWidth,sum+count);w++)patterns[w].push(mask);
    for(let i=start;i<labels.length;i++)if(sum+labels[i]<=maxWidth)
      dfs(i+1,sum+labels[i],count+1,mask|(1<<i));
  }
  dfs(0,0,0,0);return patterns;
}
function sampledBands(patterns,widths,multiplicities,limit=Infinity) {
  const groups=new Map();
  for(let i=0;i<widths.length;i++)if(widths[i])groups.set(widths[i],(groups.get(widths[i])||0)+multiplicities[i]);
  const state=[...groups].map(([width,need])=>({width,need,start:0})),trace=[];
  let nodes=0,capped=false;
  function search(used) {
    if(++nodes>limit){capped=true;return false;}
    let pick=null,options=null,room=Infinity;
    for(const g of state)if(g.need){const list=patterns[g.width],choices=[];
      for(let j=g.start;j<list.length;j++)if(!(list[j]&used))choices.push(j);
      if(choices.length<g.need)return false;
      const cost=choices.length/g.need;if(cost<room){pick=g;options=choices;room=cost;}}
    if(!pick)return true;
    const old=pick.start;pick.need--;
    for(const j of options){pick.start=j+1;const mask=patterns[pick.width][j];trace.push([pick.width,mask]);
      if(search(used|mask))return true;trace.pop();if(capped)break;}
    pick.need++;pick.start=old;return false;
  }
  const found=search(0);return {status:found?'possible':capped?'partial':'excluded',nodes,trace:found?trace:null};
}
export {bandPatterns,sampledBands};