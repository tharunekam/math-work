// Prescribe one newly discovered complete board, then choose disjoint known
// square boards in increasing catalogue order. Detect an uncovered last
// inventory whose total area is the square of a feasible integral side.
export function shortSquareTails(index, compatible, first, maximum, maxTail, budget=2000000) {
  const anchor=BigInt("0x"+first);
  const bitArea=Array.from({length:maximum},(_,i)=>(i+1)*(i+2));
  function properties(m) {
    const mask=m;
    let count=0,area=0;
    for(let i=0; m; m>>=1n,i++)if(m&1n){count++;area+=bitArea[i];}
    return {mask,count,area};
  }
  const a=properties(anchor),rows=[];
  for(let i=0;i<compatible.nrows;i++) {
    const m=compatible.value(i);
    if(m>=(1n<<BigInt(maximum)))break;
    rows.push(properties(m));
  }
  const trail=[],found=[],abandoned=new Set();
  let nodes=0,pairs=0,limited=false;
  function dfs(used,count,area,firstRow) {
    nodes++;
    if(limited)return;
    const highest=used.toString(2).length;
    for(let n=Math.max(highest,count+2);n<=Math.min(maximum,count+maxTail);n++) {
      if(n%4===1)continue;
      const remainder=n*(n+1)*(n+2)/3-area, side=Math.sqrt(remainder);
      if(!Number.isInteger(side)||!side||side%2)continue;
      const need=((1n<<BigInt(n))-1n)^used;
      if(need.toString(2).length>=side)continue;
      const key=n+"/"+need.toString(16);
      if(abandoned.has(key))continue;
      abandoned.add(key);
      found.push({n,side,remaining:need.toString(16),remainingCount:n-count,anchor:first,
        otherBoards:trail.map(j=>rows[j].mask.toString(16)),alreadyKnown:index.lookup(need)!==undefined});
    }
    for(let i=firstRow;i<rows.length;i++) {
      if(++pairs>budget){limited=true;return;}
      const b=rows[i];
      if(count+b.count>maximum-2 || (b.mask&used))continue;
      trail.push(i);dfs(used|b.mask,count+b.count,area+b.area,i+1);trail.pop();
      if(limited)return;
    }
  }
  dfs(anchor,a.count,a.area,0);
  return {anchor:first,compatible:rows.length,nodes,pairs,limited,found};
}
