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
function weightedBranch(data,patterns,roundLimit=60,nodeLimit=20000) {
 const qs=[3,5,7,11],N=data.shifts.length,ss=data.shifts.map(BigInt),rr=qs.map(p=>ss.map(n=>Number(n%BigInt(p))));
 function items(h){const out=[];for(let j=0;j<h.length;j++){const a=parseInt(h[h.length-1-j],16);for(let i=0;i<4;i++)if(a&(1<<i))out.push(4*j+i)}return out}
 const gs=data.groups.filter(g=>!qs.includes(Number(g.q))).map(g=>g.bins.map(x=>items(x[1])));
 const rows=[];
 for(const f of patterns){let nodes=0,checks=0;
 function go(A,remain,k){if(++nodes>nodeLimit)return -1;if(A.length<=2*k)return 1;if(!k)return 0;
  const active=new Uint8Array(N);for(const i of A)active[i]=1;
  const groups=[];for(const g of remain){const bins=[];for(const b of g){const m=b.filter(i=>active[i]);if(m.length>2)bins.push(m)}if(bins.length)groups.push(bins)}
  if(!groups.length)return 0;
  const w=new Float64Array(N),v=new Int32Array(N),hits=new Uint8Array(N);for(const i of A)w[i]=1;
  const poss=groups.map(g=>new Uint8Array(g.length+1).fill(1));
  let bestG=0;
  for(let it=0;it<roundLimit;it++){checks++;
   let mx=0;for(const i of A)mx=Math.max(mx,w[i]);let S=0,first=-1,second=-1;
   for(const i of A){v[i]=Math.round(2e5*w[i]/mx);S+=v[i];if(first<0||v[i]>v[first]){second=first;first=i}else if(second<0||v[i]>v[second])second=i}
   const pair=[first,second],pc=v[first]+v[second],top=[],scores=[];
   for(let gi=0;gi<groups.length;gi++){const g=groups[gi];let cap=pc,bi=-1;const z=[];for(let b=0;b<g.length;b++){let c=0;for(const i of g[b])c+=v[i];z.push(c);if(c>cap){cap=c;bi=b}}scores.push(z);if(bi>=0)top.push([cap,gi,bi])}
   top.sort((a,b)=>b[0]-a[0]);const ranks=new Int32Array(groups.length).fill(k+1);
   for(let a=0;a<k&&a<top.length;a++)ranks[top[a][1]]=a;
   let ub=0;hits.fill(0);for(let a=0;a<k;a++){const [c,gi,bi]=top[a]??[pc,-1,-1];ub+=c;for(const i of (gi<0?pair:groups[gi][bi]))hits[i]++}
   if(ub<S)return 0;
   const kth=top[k-1]?.[0]??pc,next=top[k]?.[0]??pc;let min=Infinity,chosenScore=-1e9;bestG=-1;
   for(let gi=0;gi<groups.length;gi++){const z=scores[gi],ok=poss[gi],a=ranks[gi],cost=a<k?top[a][0]:kth;
    const rest=ub-cost;if(a<k&&rest+next<S)ok[z.length]=0;
    let c=ok[z.length];for(let b=0;b<z.length;b++){if(rest+z[b]<S)ok[b]=0;c+=ok[b]}
    if(!c)return 0;
    if(c===1 && ok[z.length])continue;
    const score=(a<k ? (k-a)*10 : 0) + (ok[z.length] ? 0 : 1000) - Math.log(c)*4;
    if(score>chosenScore){min=c;chosenScore=score;bestG=gi}
   }
   const eta=it<12?0.44:it<38?0.23:0.12;
   for(const i of A)w[i]=w[i]/mx*Math.exp(-eta*hits[i]);
  }
  if(bestG<0)return 0;
  const g=groups[bestG],ok=poss[bestG],rest=groups.map((t,i)=>i===bestG?[]:t.filter((b,j)=>poss[i][j])).filter(t=>t.length);
  const options=g.map((b,i)=>[b,i]).filter(([b,i])=>ok[i]).sort((a,b)=>b[0].length-a[0].length);
  for(const [b] of options){const hit=new Uint8Array(N);for(const i of b)hit[i]=1;const sol=go(A.filter(i=>!hit[i]),rest,k-1);if(sol)return sol}
  return ok[g.length]?go(A,rest,k):0;
 }
 const A=Array.from({length:N},(_,i)=>i).filter(i=>f.every((x,h)=>x!==rr[h][i]));
 const result=go(A,gs,12-f.filter(x=>x>=0).length);rows.push({f,result,nodes,checks});}
 return rows;
}
const fs=await import('node:fs');
const cases=JSON.parse(fs.readFileSync(new URL('twelve-weighted-181.json',import.meta.url),'utf8')).surv;
const result=weightedBranch(finiteCertificate([2,4,5,7],1,181,12),cases,32,20000);
if(result.some(x=>x.result!==0))throw Error('unresolved branch');
console.log(JSON.stringify(result));
