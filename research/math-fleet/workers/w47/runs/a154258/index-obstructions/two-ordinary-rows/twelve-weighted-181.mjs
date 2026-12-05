function finiteCertificate(rowIndices, parity, ceiling, budget) {
  const fib = [0n, 1n];
  while (fib.length <= Math.max(ceiling, ...rowIndices)) fib.push(fib.at(-2)+fib.at(-1));
  const shifts = [...new Set(rowIndices.flatMap(s => fib.slice(2, ceiling+1)
    .filter(y => Number((fib[s]+y)%2n)!==parity && ((fib[s]|y)&1n)).map(y => fib[s]+y*y)))]
    .sort((a,b)=>a<b?-1:a>b?1:0);
  const bits = shifts.map((_,i)=>1n<<BigInt(i));
  const full = (1n << BigInt(bits.length)) - 1n;
  function count(x) {let n=0;while(x){n++;x&=x-1n}return n}
  function gcd(a,b) {if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}
  function power(a,e,m) {let r=1n;while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n}return r}
  const cachePrime = new Map();
  function certifiedPrime(p) {
    if (cachePrime.has(p)) return cachePrime.get(p);
    if (p>=(1n<<64n)) return false;
    let d=p-1n,h=0;
    while(!(d&1n)){h++;d>>=1n}
    const answer=[2n,325n,9375n,28178n,450775n,9780504n,1795265022n].every(w=>{
      if(w%p===0n)return true;
      let z=power(w,d,p);
      if(z===1n||z===p-1n)return true;
      for(let i=1;i<h;i++){z=z*z%p;if(z===p-1n)return true}
      return false;
    });
    cachePrime.set(p,answer);
    return answer;
  }
  const labels=new Map();
  function primeGroup(p) {
    if(labels.has(p))return labels.get(p);
    const buckets=new Map();
    for(let i=0;i<shifts.length;i++){
      const r=shifts[i]%p;
      buckets.set(r,(buckets.get(r)??0n)|bits[i]);
    }
    const many=[...buckets.values()].filter(m=>count(m)>1);
    const o={p,tag:1n<<BigInt(labels.size),buckets,many,largest:many.reduce((a,m)=>Math.max(a,count(m)),1)};
    labels.set(p,o);
    return o;
  }
  const small=[];
  for(let q=3;q<=401;q+=2)if(!small.some(o=>q%Number(o.p)===0))small.push(primeGroup(BigInt(q)));
  const pair=shifts.map(()=>[]), wild=new Set();
  for(let i=1;i<shifts.length;i++)for(let j=0;j<i;j++){
    let d=shifts[i]-shifts[j], choices=[];
    while(!(d&1n))d>>=1n;
    for(const o of small)if(d%o.p===0n){
      choices.push([o.tag,o.buckets.get(shifts[i]%o.p)]);
      while(d%o.p===0n)d/=o.p;
    }
    if(d>1n){
      let block=[[d,0n]];
      for(let h=0;h<shifts.length;h++){
        const next=[];
        for(const [u,mask]of block){
          const g=gcd(shifts[h]-shifts[i],u);
          if(g===1n)next.push([u,mask]);
          else if(g===u)next.push([u,mask|bits[h]]);
          else {
            let rest=u, common=g;
            while(common>1n){rest/=common;common=gcd(rest,g)}
            if(rest>1n)next.push([rest,mask]);
            next.push([u/rest,mask|bits[h]]);
          }
        }
        block=next;
      }
      for(const [u,m] of block){
        if(certifiedPrime(u))choices.push([primeGroup(u).tag,m]);
        else {wild.add(m);choices.push([0n,m])}
      }
    }
    pair[i][j]=choices;
  }
  const groups=[...labels.values()].map(o=>({q:String(o.p),bins:[...o.buckets].filter(z=>count(z[1])>2).map(([r,m])=>[String(r),m,count(m)])})).filter(o=>o.bins.length);
  for(const m of wild)if(count(m)>2)groups.push({q:"unlabeled",bins:[["",m,count(m)]]});
  return {shifts:shifts.map(String),groups:groups.map(g=>({q:g.q,bins:g.bins.map(([r,m,z])=>[r,m.toString(16),z])}))};
}
function weightedCore(data,patterns,limit=80,proofs=false) {
 const primes=[3,5,7,11],N=data.shifts.length,ss=data.shifts.map(BigInt),rs=primes.map(p=>ss.map(h=>Number(h%BigInt(p))));
 function items(h){const x=[];for(let i=0;i<h.length;i++){const c=parseInt(h[h.length-1-i],16);for(let b=0;b<4;b++)if(c&(1<<b))x.push(i*4+b)}return x}
 const groups=data.groups.filter(g=>!primes.includes(Number(g.q))).map(g=>g.bins.map(b=>items(b[1])));
 const neg=[],surv=[];let totalIters=0;
 for(const f of patterns){
  const k=12-f.filter(r=>r>=0).length,A=[];for(let i=0;i<N;i++)if(f.every((a,j)=>a!==rs[j][i]))A.push(i);
  const w=new Float64Array(N),v=new Int32Array(N),hits=new Uint8Array(N);for(const i of A)w[i]=1;
  let found=false;
  for(let it=0;it<limit;it++){totalIters++;let mx=0;for(const i of A)mx=Math.max(mx,w[i]);let S=0,first=-1,second=-1;
   for(const i of A){v[i]=Math.round(2e5*w[i]/mx);S+=v[i];if(first<0||v[i]>v[first]){second=first;first=i}else if(second<0||v[i]>v[second])second=i}
   const pair=[first,second],pairCost=v[first]+v[second],top=[];
   for(const g of groups){let max=pairCost,b=null;for(const inds of g){let c=0;for(const i of inds)c+=v[i];if(c>max){max=c;b=inds}}if(b)top.push([max,b])}
   top.sort((a,b)=>b[0]-a[0]);let B=0;hits.fill(0);
   for(let z=0;z<k;z++){const [s,inds]=top[z]??[pairCost,pair];B+=s;for(const i of inds)hits[i]++}
   if(B<S){neg.push(proofs?[f,it+1,B,S,A.map(i=>v[i])]:[f,it+1,B,S]);found=true;break}
   const learning=it<10?0.45:it<35?0.23:it<100?0.12:0.08;
   for(const i of A)w[i]=w[i]/mx*Math.exp(-learning*hits[i]);
  }
  if(!found)surv.push(f)
 }
 return {patterns:patterns.length,limit,totalIters,neg,surv};
}
const fs=await import('node:fs');
let p=JSON.parse(fs.readFileSync(new URL('weighted-small-core-frontier.json',import.meta.url),'utf8')).surv;
for(const [ceiling,cap] of [[111,100],[181,200]]){const g=finiteCertificate([2,4,5,7],1,ceiling,12);const report=weightedCore(g,p,cap);console.log(JSON.stringify({ceiling,report}));p=report.surv;}
