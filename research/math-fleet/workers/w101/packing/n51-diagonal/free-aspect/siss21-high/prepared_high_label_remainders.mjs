// Build the high-label and eight-low-label indices once, in increasing mask
// order. Prefix cutoffs can then stop each bucket at its first oversized board.
export function prepareHighLabelRemainders(values,first=127,maximum=198) {
  const masks=values.slice().sort((a,b)=>a<b?-1:a>b?1:0);
  const previous=(1n<<BigInt(first-1))-1n,top=(1n<<BigInt(maximum))-1n,group=top^previous;
  const columns=Array.from({length:maximum-first+1},()=>new Map);
  const bitIndex=new Map(columns.map((_,i)=>[1n<<BigInt(i),i]));
  for(const mask of masks){
    if(mask>top)break;
    const tag=Number(mask&255n);
    for(let v=(mask&group)>>BigInt(first-1);v;){
      const bit=v&-v;v^=bit;const col=columns[bitIndex.get(bit)];
      if(!col.has(tag))col.set(tag,[]);
      col.get(tag).push(mask);
    }
  }
  return (n,maximumNodes=1000000)=>{
  const full=(1n<<BigInt(n))-1n,required=full^previous;
  if(first>n||n>maximum)throw Error("Invalid prefix cutoff");
  const rank=columns.slice(0,n-first+1).map((col,i)=>{
    let count=0;
    for(const bucket of col.values()){
      let lo=0,hi=bucket.length;
      while(lo<hi){const mid=(lo+hi)>>>1;if(bucket[mid]<=full)lo=mid+1;else hi=mid;}
      count+=lo;
    }
    return [i,count];
  }).sort((a,b)=>a[1]-b[1]);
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
        if(bucket)for(const m of bucket){if(m>full)break;checks++;if(!(used&m)){options.push(m);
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
  };
}
