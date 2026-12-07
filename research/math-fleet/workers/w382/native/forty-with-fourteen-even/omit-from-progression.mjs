/** Branch on the first absent site of an unbroken physical progression. */
export function omitFromProgression(seed, target) {
  const bits=Array.from({length:90},(_,i)=>1n<<BigInt(i)),index=new Map(bits.map((b,i)=>[b,i]));
  const full=(1n<<90n)-1n;
  const degree=w=>{let n=0;for(;w;w&=w-1n)n++;return n;};
  const all=[];
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++)all.push(bits[a]|bits[a+d]|bits[a+2*d]|bits[a+3*d]);
  let nodes=0,forcedCalls=0,packedCalls=0;const solutions=[];
  function complete(w,free,need) {
    if(!need){solutions.push(w.toString());return;}
    if(degree(free)<need)return;
    for(let z=free;z;z&=z-1n){const q=z&-z;complete(w|q,z^q,need-1);}
  }
  function search(yes,free,need,constraints) {
    nodes++;
    if(need<0)return;
    let forced=0n;
    for(const c of constraints){
      if(!c)return;
      if(!(c&(c-1n)))forced|=c;
    }
    if(forced){forcedCalls++;free&=~forced;constraints=constraints.filter(c=>!(c&forced));}
    const n=degree(free);
    if(n<need)return;
    if(!constraints.length||need===0){complete(yes,free,need);return;}
    let disjoint=0n,spare=n-need,short=10;
    const scores=new Uint16Array(90),narrow=[];
    for(const c of constraints){
      if(!(disjoint&c)){disjoint|=c;if(--spare<0){packedCalls++;return;}}
      const k=degree(c);
      if(k<short){narrow.length=0;short=k;}
      if(k===short)narrow.push(c);
      for(let z=c;z;z&=z-1n)scores[index.get(z&-z)]+=k===2?12:k===3?3:1;
    }
    let max=-1,chosen=0n;
    for(const c of narrow){let s=0;for(let z=c;z;z&=z-1n)s+=scores[index.get(z&-z)];if(s>max){max=s;chosen=c;}}
    const candidates=[];for(let z=chosen;z;z&=z-1n)candidates.push(z&-z);
    candidates.sort((a,b)=>scores[index.get(b)]-scores[index.get(a)]);
    let prefix=0n,delta=0;
    for(const off of candidates) {
      const next=[];for(const c of constraints)if(!(c&off))next.push(c&~prefix);
      search(yes|prefix,free&~(prefix|off),need-delta,next);
      prefix|=off;delta++;
    }
  }
  const starting=[...new Set(all.map(c=>c&~seed))].sort((a,b)=>degree(a)-degree(b));
  const essential=[];for(const c of starting)if(!essential.some(r=>(r&c)===r))essential.push(c);
  search(seed,full^seed,target-degree(seed),essential);
  solutions.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  if(new Set(solutions).size!==solutions.length)throw Error('overlapping omission branches');
  return {nodes,forcedCalls,packedCalls,solutions};
}