export function reconcile(src,table){
  const cases=[...src.matchAll(/no_match count \(e:=(\d+)\) \(q:=(\d+)\) \(a:=(\d+)\) \(delta:=(\d+)\) \(required:=(\d+)\)\s*\(modulus:=(\d+)\) \(residue:=(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  const raw=table.match(/def allCounts : List \(Nat × Nat\) := \[([\s\S]*?)\]/)[1];
  const ranks=[...raw.matchAll(/\((\d+),\s*(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  const ids=table.match(/def encoded : List Nat := \[([\s\S]*?)\]/)[1].match(/\d+/g).map(Number);
  if(cases.length!==82 || ranks.length!==82 || ids.length!==82 || new Set(ids).size!==82)throw Error("invalid table lengths");
  const exact=new Map(ranks);
  const groups=new Map();
  for(const c of cases){if(!groups.has(c[2]))groups.set(c[2],[]);groups.get(c[2]).push(c);}
  const top=Math.max(...ranks.map(x=>x[0])), limit=Math.floor(Math.sqrt(top));
  if(limit*limit>top || (limit+1)**2<=top)throw Error("sieve cutoff");
  const marked=new Uint8Array(limit+1), primes=[];
  for(let p=2;p<=limit;p++){if(marked[p])continue;primes.push(p);for(let k=p*p;k<=limit;k+=p)marked[k]=1;}
  const intervals=[],checks=[],gaps={};
  for(const [a,group] of groups){
    const hi=Math.max(...group.map(row=>row[1])), lo=a+1;
    const dead=new Uint8Array(hi-a);
    for(const p of primes){if(p*p>hi)break;for(let j=(p-lo%p)%p;j<dead.length;j+=p)dead[j]=1;}
    const sum=[0];for(const n of dead)sum.push(sum.at(-1)+(n===0?1:0));
    intervals.push({from_exclusive:a,to_inclusive:hi,primes:sum.at(-1),rows:group.length});
    for(const [e,q,anchor,d,forbidden,m,r] of group){
      const i=checks.length,index=Math.floor(e/32),count=exact.get(q),base=exact.get(anchor);
      if(ranks[i][0]!==q||ids[i]!==e||e%32*(index+1322164)-20868473!==q || forbidden+d!==index ||
         sum[q-a]!==d || base+d!==count || base%m!==r || forbidden%m===r || count===index)throw Error("case "+i);
      const gap=count-index;gaps[gap]=(gaps[gap]||0)+1;
      checks.push({encoded:e,argument:q,index,actual_count:count,canonical_offset:d,gap});
    }
  }
  return {sieve_limit:limit,sieving_primes:primes.length,intervals,checks,gaps};
}
