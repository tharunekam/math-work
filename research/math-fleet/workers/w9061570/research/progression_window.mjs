function sieveProgressions(rows, lowerDigits, upperDigits, limit) {
  const primeLimit = limit;
  if (!Number.isSafeInteger(primeLimit) || primeLimit > 30000000) throw Error("Unsafe sieve bound");
  const composite = new Uint8Array(primeLimit+1);
  const primes = [];
  for(let p=2;p<=primeLimit;p++){
    if(composite[p])continue;
    primes.push(p);
    if(p*p<=primeLimit)for(let k=p*p;k<=primeLimit;k+=p)composite[k]=1;
  }
  const power=(a,k,p)=>{
    let v=1;
    while(k){if(k%2)v=(v*a)%p;a=(a*a)%p;k=Math.floor(k/2);}
    return v;
  };
  const candidates = [];
  for(const family of rows){
    const {F,C,first,period}=family,d=F-10;
    const a=Math.max(0,Math.ceil((lowerDigits-first)/period)),b=Math.floor((upperDigits-first)/period);
    if(a>b)continue;
    const familyRows=[];
    for(let t=a;t<=b;t++)familyRows.push({F,C,t,length:first+t*period,period,factor:null});
    let unknown=familyRows.length;
    for(const p of primes){
      if(p===2||p===5||d%p===0||(10*C)%p===0)continue;
      const initial=((10*C)%p)*power(10,first+a*period,p)%p;
      const step=power(10,period,p);
      let value=initial;
      for(const row of familyRows){
        if(row.factor===null&&value===p-1){row.factor=p;unknown--;}
        value=value*step%p;
      }
      if(!unknown)break;
    }
    candidates.push(...familyRows);
  }
  return {lower_digits:lowerDigits,upper_digits:upperDigits,prime_cutoff:primeLimit,proven_sieve_primes:primes.length,
    candidates:candidates.length,proper_factor_count:candidates.filter(x=>x.factor!==null).length,
    open_after_sieve:candidates.filter(x=>x.factor===null).length,rows:candidates};
}

function extendPrimeSieve(rows, from, to) {
  if(!Number.isSafeInteger(from)||!Number.isSafeInteger(to)||from<2||from>to||to>30000000)throw Error("invalid safe prime range");
  const maxBase=Math.floor(Math.sqrt(to));
  const baseFilter=new Uint8Array(maxBase+1),base=[];
  for(let p=2;p<=maxBase;p++)if(!baseFilter[p]){base.push(p);if(p*p<=maxBase)for(let a=p*p;a<=maxBase;a+=p)baseFilter[a]=1;}
  const power=(a,k,p)=>{let ans=1;while(k){if(k%2)ans=ans*a%p;k=Math.floor(k/2);if(k)a=a*a%p;}return ans;};
  const unresolved=new Map();
  for(const row of rows)if(row.factor===null){
    const key=row.F;
    if(!unresolved.has(key))unresolved.set(key,[]);
    unresolved.get(key).push(row);
  }
  const group=[...unresolved.values()].map(x=>x.sort((a,b)=>a.t-b.t));
  let primesTested=0,found=0;
  for(let lo=from;lo<=to;lo+=131072){
    const hi=Math.min(to,lo+131071), composite=new Uint8Array(hi-lo+1);
    for(const p of base)for(let a=Math.max(p*p,Math.ceil(lo/p)*p);a<=hi;a+=p)composite[a-lo]=1;
    for(let s=lo;s<=hi;s++){
      if(composite[s-lo])continue;
      primesTested++;
      for(const g of group){
        const R=g[0],d=R.F-10;
        if(d%s===0||(10*R.C)%s===0)continue;
        let residue=10*R.C%s*power(10,R.length,s)%s,last=R.t;
        const step=power(10,R.period,s);
        for(const r of g){
          if(r.factor)continue;
          const delta=r.t-last;
          if(delta)residue=residue*power(step,delta,s)%s;
          if(residue===s-1){r.factor=s;found++;}
          last=r.t;
        }
      }
    }
  }
  return {from,to,primes:primesTested,additional_factors:found,remaining:rows.filter(x=>x.factor===null).length};
}

function fermatWindow(row,previous,budgetMs) {
  const digest = {F:row.F,C:row.C,t:row.t,length:row.length,period:row.period};
  const d=BigInt(row.F-10), power=10n**BigInt(row.length), a=10n*BigInt(row.C)*power+1n;
  if(a%d!==0n)throw Error("non-integral candidate");
  const q=a/d;
  if(q>=power||10n*q<power)throw Error("wrong digit width");
  const digits=(q-1n).toString(2);
  let done=0,r=1n;
  if(previous){
    if(JSON.stringify(previous.input)!==JSON.stringify(digest)||previous.total_bits!==digits.length)throw Error("changed candidate");
    if(!Number.isSafeInteger(previous.bits_completed)||previous.bits_completed<0||previous.bits_completed>digits.length)throw Error("invalid cursor");
    done=previous.bits_completed;r=BigInt(previous.residue);
    if(r<0n||r>=q)throw Error("invalid residue");
  }
  const endTime=Date.now()+budgetMs;
  while(done<digits.length){
    r=(r*r)%q;
    if(digits[done]==="1")r=(2n*r)%q;
    done++;
    if(done%32===0 && Date.now()>=endTime)break;
  }
  const complete=done===digits.length;
  return {input:digest,total_bits:digits.length,bits_completed:done,residue:String(r),
    complete,fermat_base:2,fermat_pass:complete?r===1n:null};
}

export { sieveProgressions, extendPrimeSieve, fermatWindow };
