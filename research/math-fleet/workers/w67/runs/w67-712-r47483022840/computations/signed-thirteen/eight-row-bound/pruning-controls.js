function checkAnalyticPruning() {
  function measure(n,adjacency) {
    let edges=0,triples=0,quadruples=0;
    const hit=(a,b,c)=>Boolean((adjacency[a]>>b&1)||(adjacency[a]>>c&1)||(adjacency[b]>>c&1));
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)edges+=adjacency[a]>>b&1;
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)triples+=hit(a,b,c);
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)
      quadruples+=hit(a,b,c)&&hit(a,b,d)&&hit(a,c,d)&&hit(b,c,d);
    return {edges,triples,quadruples,value:(n-3)*triples-quadruples-(n-3)*(n-4)*edges};
  }
  const pop=word=>{let count=0;for(;word;word&=word-1)count++;return count;};
  let degreeSteps=0,cycleSteps=0;
  function verify(n,word) {
    const adjacency=Array(n).fill(0);
    let bit=0;
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++,bit++)if(word>>bit&1){adjacency[a]|=1<<b;adjacency[b]|=1<<a;}
    const original=measure(n,adjacency);
    let current=original;
    function remove(a,b,kind){
      adjacency[a]&=~(1<<b);adjacency[b]&=~(1<<a);
      const next=measure(n,adjacency);
      if(next.value<current.value)throw Error("pruning decreased the potential");
      if(kind==="degree")degreeSteps++;else cycleSteps++;
      current=next;
    }
    while(true){
      const a=adjacency.findIndex(mask=>pop(mask)>=3);
      if(a<0)break;
      const first=adjacency[a]&-adjacency[a];
      remove(a,Math.log2(first),"degree");
    }
    let seen=0,components=0;
    for(let start=0;start<n;start++){
      if((seen>>start&1)||adjacency[start]===0)continue;
      const queue=[start],component=[];seen|=1<<start;
      for(let pos=0;pos<queue.length;pos++){
        const a=queue[pos];component.push(a);
        for(let b=0;b<n;b++)if((adjacency[a]>>b&1)&&!(seen>>b&1)){seen|=1<<b;queue.push(b);}
      }
      if(component.every(a=>pop(adjacency[a])===2)){
        const a=component[0],first=adjacency[a]&-adjacency[a];
        remove(a,Math.log2(first),"cycle");
      }
      components++;
    }
    const m=current.edges,c=components;
    if(m+c>n||c>m)throw Error("path-forest component bound");
    const formula=(n-4)*c+(n-2)*m-m*(m-1)/2;
    if(current.value!==formula)throw Error("path-forest formula");
    let maximum=0;
    for(let count=0;count<n;count++)for(let parts=0;parts<=count;parts++)if(count+parts<=n)
      maximum=Math.max(maximum,(n-4)*parts+(n-2)*count-count*(count-1)/2);
    if(original.value>maximum)throw Error("analytic upper bound");
    return original.value;
  }
  let maximumSix=-Infinity,maximumEight=-Infinity;
  for(let word=0;word<(1<<15);word++)maximumSix=Math.max(maximumSix,verify(6,word));
  let state=1729;
  for(let iteration=0;iteration<4096;iteration++){
    state=(Math.imul(1664525,state)+1013904223)>>>0;
    maximumEight=Math.max(maximumEight,verify(8,state&((1<<28)-1)));
  }
  const pairs=[];for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)pairs.push([a,b]);
  let matching=0;pairs.forEach(([a,b],edge)=>{if(a%2===0&&b===a+1)matching|=1<<edge;});
  const matchingValue=verify(8,matching);
  if(matchingValue!==34||matchingValue<=33)throw Error("matching threshold control");
  return {all_six_vertex_graphs:1<<15,sampled_eight_vertex_graphs:4096,degree_steps:degreeSteps,
    cycle_steps:cycleSteps,maximum_six:maximumSix,maximum_sampled_eight:maximumEight,
    matching_eight_value:matchingValue,threshold33_rejected:true};
}
console.log(JSON.stringify(checkAnalyticPruning(),null,2));
