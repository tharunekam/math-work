/** Compute upward monotonicity certificates as inclusion relations between reduced BDD nodes. */
export function implicationPairs(levels){
  const nodes=[null,null];for(let j=0;j<levels.length;j++)for(const [l,r]of levels[j])nodes.push([j,l,r]);
  const seen=new Map(),pairs=[];
  function included(a,b){
    if(a===0||b===1||a===b)return 0;
    if(a===1&&b===0)throw Error('counterexample to upward closure');
    const key=a*32768+b;if(seen.has(key))return seen.get(key);
    const j=Math.max(nodes[a]?.[0]??-1,nodes[b]?.[0]??-1);
    if(j<0)throw Error('invalid terminals');
    const al=nodes[a]?.[0]===j?nodes[a][1]:a,ar=nodes[a]?.[0]===j?nodes[a][2]:a;
    const bl=nodes[b]?.[0]===j?nodes[b][1]:b,br=nodes[b]?.[0]===j?nodes[b][2]:b;
    const left=included(al,bl),right=included(ar,br);
    const i=pairs.length+1;pairs.push([a,b,left,right]);seen.set(key,i);return i;
  }
  const local=[];for(const row of nodes.slice(2))local.push(included(row[1],row[2]));
  return {pairs,local};
}
