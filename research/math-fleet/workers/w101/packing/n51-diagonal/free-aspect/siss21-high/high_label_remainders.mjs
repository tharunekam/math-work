// The prescribed upper labels must be covered by pairwise disjoint
// physically constructed boards. Keep one decomposition per residual
// low inventory, including cases where two decompositions use the same labels.
export function highLabelRemainders(values,n,first=127,maximumNodes=1000000) {
  const full=(1n<<BigInt(n))-1n,previous=(1n<<BigInt(first-1))-1n,required=full^previous;
  if(first<1||first>n)throw Error("Invalid required interval");
  const columns=Array.from({length:n-first+1},()=>new Map);
  for(const mask of values){
    if(mask>full||!(mask&required))continue;
    for(let v=(mask&required)>>BigInt(first-1);v;){
      const b=v&-v;v^=b;const i=b.toString(2).length-1,tag=Number(mask&255n);
      if(!columns[i].has(tag))columns[i].set(tag,[]);
      columns[i].get(tag).push(mask);
    }
  }
  const rank=columns.map((b,i)=>[i,Array.from(b.values()).reduce((s,r)=>s+r.length,0)]).sort((a,b)=>a[1]-b[1]);
  const seen=new Set,solutions=new Map,trail=[];let nodes=0,checks=0,limited=false;
  function visit(used){
    if(seen.has(used))return;
    if(nodes>=maximumNodes){limited=true;return;}
    nodes++;seen.add(used);
    const uncovered=required&~used;
    if(!uncovered){const rem=full^used;
      if(!solutions.has(rem))solutions.set(rem,trail.map(m=>m.toString(16)));
      return;
    }
    const allowed=Number((~used)&255n);
    let best=null;
    for(const [i] of rank){
      if(!(uncovered&1n<<BigInt(first+i-1)))continue;
      const options=[];
      buckets:for(let tag=allowed;;tag=(tag-1)&allowed){
        const bucket=columns[i].get(tag);
        if(bucket)for(const m of bucket){checks++;if(!(used&m)){options.push(m);
          if(best&&options.length>=best.length)break buckets;}}
        if(!tag)break;
      }
      if(!options.length)return;
      if(!best||options.length<best.length)best=options;
      if(best.length===1)break;
    }
    for(const mask of best){trail.push(mask);visit(used|mask);trail.pop();if(limited)return;}
  }
  visit(0n);
  return {n,first,nodes,checks,limited,rows:Array.from(solutions,([m,decomposition])=>[m.toString(16),decomposition])};
}
