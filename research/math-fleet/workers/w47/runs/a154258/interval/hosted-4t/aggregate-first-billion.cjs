function aggregate(files) {
  const base=3000000000000, high=base+1000000000, fib=[0,1];while(fib.at(-1)<=high)fib.push(fib.at(-1)+fib.at(-2));
  const shifts=[new Set,new Set];for(let t=2;fib[t]**2<=high-4;t++)for(let s=2;fib[s]+fib[t]**2<=high-3;s++){
    if(fib[s]%2||fib[t]%2){const u=fib[s]+fib[t]**2;shifts[1-u%2].add(u)}}
  const limit=Math.ceil(Math.sqrt(high)),table=new Uint8Array(limit+1);table.fill(1,2);
  for(let p=2;p*p<=limit;p++)if(table[p])for(let j=p*p;j<=limit;j+=p)table[j]=0;
  const primes=[];for(let p=3;p<=limit;p+=2)if(table[p])primes.push(p);
  let end=base,total=0,extrema=0,exclusions=0;const parts=[],parities=[0,1].map(parity=>({parity,count:0,large:0,largest_minimum_shift:0}));
  for(const [file,z] of files){if(z.low!==end+1||z.uncovered!==0||z.count!==z.high-z.low+1)throw Error("input gap in "+file);
    for(const c of z.records){if(c.lo!==end+1||c.hi<c.lo||c.hi>z.high||c.parities.length!==2)throw Error("row gap");
      const seen=new Set();for(const q of c.parities){let k=q.parity,n=q.attaining,u=q.largest_minimum,e=q.extremal;
        const first=c.lo+((k-c.lo%2+2)%2),len=Math.floor((c.hi-first)/2)+1;
        if((k!==0&&k!==1)||seen.has(k)||q.count!==len||n%2!==k||n<c.lo||n>c.hi||q.small+q.large!==q.count||e.p!==n-u||fib[e.s]+fib[e.t]**2!==u||!shifts[k].has(u)||e.p%2!==1)throw Error("extremum");
        for(const p of primes){if(p*p>e.p)break;if(e.p%p===0)throw Error("composite extremal witness")}
        const expected=[...shifts[k]].filter(v=>v<u).sort((a,b)=>a-b);if(expected.length!==e.smaller_displacements_and_divisors.length)throw Error("missing smaller offset");
        for(let j=0;j<expected.length;j++){const [v,d]=e.smaller_displacements_and_divisors[j];if(expected[j]!==v||d<2||d>=n-v||(n-v)%d)throw Error("bad exclusion");exclusions++}
        const agg=parities[k];agg.count+=q.count;agg.large+=q.large;if(u>agg.largest_minimum_shift)Object.assign(agg,{largest_minimum_shift:u,first_attaining:n,prime:e.p,s:e.s,t:e.t});seen.add(k);total+=q.count;extrema++
      }end=c.hi
    }if(end!==z.high)throw Error("truncated row");parts.push({file,low:z.low,high:z.high,previous:z.previous??null})
  }
  if(end!==high||total!==1000000000)throw Error("incomplete census");
  return {low:base+1,high:end,total,uncovered:0,prior_upper:base,prior_receipt:"32fb1fc89d1f61142f66017be9b48f7eb5bbc69a",scope:"Exact finite computation outside Lean",parities,independently_rechecked_extrema:extrema,independently_rechecked_composite_divisors:exclusions,parts}
}
const fs=require('node:fs'),path=require('node:path');const names=["first-ten-million.json","prefix-01-hundred-million.json","prefix-02-hundred-million.json","prefix-03-hundred-million.json","prefix-04-hundred-million.json","prefix-05-hundred-million.json","prefix-06-hundred-million.json","prefix-07-hundred-million.json","prefix-08-hundred-million.json","prefix-09-hundred-million.json","prefix-10-hundred-million.json"];
console.log(JSON.stringify(aggregate(names.map(p=>[p,JSON.parse(fs.readFileSync(path.join(__dirname,p),'utf8'))])),null,2));
