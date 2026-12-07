function everyForwardEdge(targets) {
  const maximum = Math.max(...targets.map(q => q.slope * (q.terminal + 1322164) - 20868473));
  const oddCount = Math.floor((maximum + 1)/2);
  const composite = new Uint32Array(Math.ceil(oddCount/32));
  composite[0] = 1;
  function marked(i) {return (composite[i>>>5] >>> (i&31)) & 1;}
  for (let p=3;p*p<maximum;p+=2) {
    if (marked((p-1)/2)) continue;
    for(let i=(p*p-1)/2;i<oddCount;i+=p) composite[i>>>5] |= 1<<(i&31);
  }
  function bits(word) {
    word -= (word>>>1) & 0x55555555;
    word = (word & 0x33333333) + ((word>>>2) & 0x33333333);
    return Math.imul((word + (word>>>4)) & 0x0f0f0f0f,0x01010101)>>>24;
  }
  const before = new Uint32Array(composite.length+1);
  for(let w=0;w<composite.length;w++) before[w+1]=before[w]+bits(~composite[w]);
  function strict(x) {
    if(x<=2) return 0;
    const end=Math.floor(x/2), w=end>>>5, q=end&31;
    return 1+before[w]+bits((~composite[w]) & (2**q-1));
  }
  const result=[];
  for(const {slope:k,terminal:T} of targets) {
    const times=new Uint16Array(T+1), histogram=[1], ranges=[];
    let first=T-1, lastTime=0, total=0, signature=2166136261;
    for(let x=T;x>0;x--) {
      const argument=Math.max(0,k*(x+1322164)-20868473);
      const rank=strict(argument);
      const to=Math.max(x,Math.min(1748116320732,rank+1));
      if(x===T) {if(to!==T)throw Error("Terminal is not fixed");}
      else {
        if(to<=x || to>T)throw Error("Expected a forward edge inside the terminal");
        const t=1+times[to];
        if(t>65535 || (t!==lastTime && t!==lastTime+1)) throw Error("Nonconsecutive hitting times");
        times[x]=t; histogram[t]=(histogram[t]??0)+1; total+=t;
        if(t!==lastTime) {
          if(lastTime>0) ranges.push([lastTime,x+1,first]);
          lastTime=t; first=x;
        }
      }
      for (const v of [rank,to,times[x]]) signature=Math.imul(signature^v,16777619)>>>0;
    }
    if(lastTime>0)ranges.push([lastTime,1,first]);
    if(histogram.reduce((a,b)=>a+b)!==T)throw Error("Missing start");
    result.push({slope:k,terminal:T,evaluated_map_edges:T,terminal_rank:strict(k*(T+1322164)-20868473),
      maximum_first_hitting_time:times[1],at_maximum:histogram.at(-1),sum_of_times:total,
      histogram,nonterminal_ranges:ranges,rolling_signature:signature.toString(16).padStart(8,"0")});
  }
  return {maximum_prime_count_argument:maximum,every_actual_edge:result.reduce((n,q)=>n+q.evaluated_map_edges,0),
    distinct_nonterminal_intervals:result.reduce((n,q)=>n+q.nonterminal_ranges.length,0),slopes:result};
}
const path=require("node:path");
const fs=require("node:fs");
const targets=[{slope:16,terminal:1868322},{slope:17,terminal:5439831},
  {slope:18,terminal:13035617},{slope:19,terminal:30841311}];
const result=everyForwardEdge(targets);
const inverse=JSON.parse(fs.readFileSync(path.join(__dirname,"all-starts.json"),"utf8"));
for(const q of result.slopes){
  const original=inverse.slopes.find(v=>v.slope===q.slope);
  const expected=original.rows.map(r=>[r.iterations,r.first_start,r.last_start]);
  if(JSON.stringify(expected)!==JSON.stringify(q.nonterminal_ranges))throw Error("Inverse and direct ranges differ");
}
result.checked_equal_to_all_817_inverse_ranges=true;
const exact=JSON.stringify(result)+"\n";
if(fs.readFileSync(path.join(__dirname,"all-forward-edges.json"),"utf8")!==exact)
  throw Error("Physical direct replay differs from the stored rows");
console.log(JSON.stringify({starts:result.every_actual_edge,ranges:result.distinct_nonterminal_intervals,
  rolling_signatures:result.slopes.map(q=>q.rolling_signature)}));
