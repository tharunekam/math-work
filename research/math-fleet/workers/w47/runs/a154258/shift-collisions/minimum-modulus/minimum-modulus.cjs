function candidateKernels(cap) {
  const primes=[];
  for(let n=3;n<=Math.floor(cap/(2*3*5*7*11*13*17));n+=2){
    let prime=true;for(const p of primes){if(p*p>n)break;if(n%p===0){prime=false;break}}if(prime)primes.push(n);
  }
  const sets=[];
  function visit(from,m,ps){
    if(ps.length>=7)sets.push({m,ps:[...ps]});
    for(let j=from;j<primes.length;j++){
      let smallestPossible=m*primes[j];
      for(let d=1;d<7-ps.length;d++){if(j+d>=primes.length){smallestPossible=Infinity;break}smallestPossible*=primes[j+d]}
      if(smallestPossible>cap)break;
      ps.push(primes[j]);visit(j+1,m*primes[j],ps);ps.pop();
    }
  }
  visit(0,2,[]);return sets.sort((a,b)=>a.m-b.m);
}

function enumerateCoverResidues(kernels,parity,T=144,nodeCap=50000000) {
  const f=[0n,1n];
  for(let i=2;i<=2*T;i++)f.push(f[i-1]+f[i-2]);
  const offsets=[];
  for(let t=6;t<=T;t++){
    const A=f[2*t-1]+f[t]**2n,B=f[2*t-3]+f[t]**2n;
    if(Number(A%2n)!==parity)offsets.push(A);
    if(t%3===1 && Number(B%2n)!==parity)offsets.push(B);
  }
  for(const d of [9,14,17,22,30,59])if(d%2!==parity)offsets.push(BigInt(d));
  const N=offsets.length,full=(1n<<BigInt(N))-1n,groups=new Map();
  const cnt32=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24};
  function pop(m){let n=0;while(m){n+=cnt32(Number(m&4294967295n));m>>=32n}return n}
  for(const p of new Set(kernels.flatMap(k=>k.ps))){
    const options=new Map(),res=offsets.map(o=>Number(o%BigInt(p)));
    res.forEach((r,i)=>options.set(r,(options.get(r)??0n)|(1n<<BigInt(i))));
    const all=[...options.entries()].map(([r,m])=>({r,m,n:pop(m)})).sort((a,b)=>b.n-a.n),ids=new Map(all.map(x=>[x.r,x]));
    groups.set(p,{p,top:all[0].n,all,idx:res.map(x=>ids.get(x))});
  }
  const found=[],nodesByDepth=[],budgets={nodes:0,rootPruned:0};
  for(const {m,ps} of kernels){
    const bases=ps.map(p=>groups.get(p)).sort((a,b)=>b.top-a.top);
    if(bases.reduce((s,p)=>s+p.top,0)<N){budgets.rootPruned++;continue}
    const chosen=[],solutions=new Set();
    function search(rest,live,n){
      budgets.nodes++;nodesByDepth[chosen.length]=(nodesByDepth[chosen.length]??0)+1;
      if(budgets.nodes>nodeCap)throw Error("finite node budget exceeded");
      if(!n){
        const out=chosen.slice().sort((a,b)=>a[0]-b[0]);
        solutions.add(JSON.stringify(out));return;
      }
      if(!rest.length)return;
      let capacity=0;const maxima=[];
      for(const p of rest){
        let top=0;
        for(const o of p.all){if(o.n<=top)break;top=Math.max(top,pop(o.m&live));}
        capacity+=top;maxima.push(top);
      }
      if(capacity<n)return;
      let i=0,bestScore=Infinity,candidates=null,Nseen=0;
      for(let shift=live;shift;shift>>=1n,i++){
        if(!(shift&1n))continue;
        const good=[];
        for(let j=0;j<rest.length;j++){
          const o=rest[j].idx[i];if(capacity-maxima[j]+o.n<n)continue;
          const hit=pop(o.m&live);if(capacity-maxima[j]+hit>=n)good.push({j,o,hit});
        }
        if(!good.length)return;
        const score=good.length*10000+good.reduce((x,y)=>x+y.hit,0);
        if(score<bestScore){bestScore=score;candidates=good}
        if(good.length===1||++Nseen>=12)break;
      }
      for(const {j,o,hit} of candidates){
        chosen.push([rest[j].p,o.r]);
        search(rest.filter((p,k)=>k!==j),live&~o.m,n-hit);
        chosen.pop();
      }
    }
    search(bases,full,N);
    if(solutions.size)found.push({m,solutions:[...solutions].map(JSON.parse)});
  }
  return {parity,T,sample:N,kernels:kernels.length,...budgets,nodesByDepth,found};
}

function checkFullOrbit(row) {
  const fperiod=p=>{let x=0,y=1;for(let k=1;k<=6*p*p;k++){const z=(x+y)%p;x=y;y=z;if(x===0&&y===1)return k}throw Error("period not found")};
  const gcd=(x,y)=>y?gcd(y,x%y):x;
  const coords=[[2,row.parity],...row.chosen],P=coords.map(([p])=>fperiod(p)).reduce((x,y)=>x/gcd(x,y)*y,3);
  const f=coords.map(([p])=>{const v=[0,1];for(let i=2;i<=2*(P+6);i++)v.push((v[i-1]+v[i-2])%p);return v});
  let tested=0,unit=null,exception=null;
  function test(family,t,ds){
    tested++;
    if(!coords.some(([p,r],j)=>ds[j]===r) && !unit)unit={family,t,shiftResidues:ds};
    if(!exception)for(const [q] of coords)if(q!==2&&coords.every(([p,r],j)=>(ds[j]+q)%p===r)){exception={family,t,prime:q};break}
  }
  for(let t=6;t<6+P;t++)for(const name of t%3===1?["A","B"]:["A"])test(name,t,coords.map(([p],j)=>(f[j][2*t-(name==="A"?1:3)]+f[j][t]**2)%p));
  for(const d of [9,14,17,22,30,59])test("small",d,coords.map(([p])=>d%p));
  let residue=0,modulus=1;for(const [p,r] of coords){while(residue%p!==r)residue+=modulus;modulus*=p}
  return {residue,modulus,coords,period:P,tested,unit,exception};
}
const cap=179096610;
const kernels=candidateKernels(cap);
const sampleResults=[0,1].map(parity=>enumerateCoverResidues(kernels,parity));
const fullPeriodCandidates=sampleResults[0].found.flatMap(k=>k.solutions.map(chosen=>checkFullOrbit({parity:0,chosen})));
const uniqueResidues=fullPeriodCandidates.filter(x=>!x.unit&&!x.exception).map(x=>x.residue).sort((a,b)=>a-b);
console.log(JSON.stringify({limit:cap,odd_factor_lower_bound:"SevenOddPrimeFactors.md: both prescribed parities require at least seven distinct odd prime divisors.",sampleResults,fullPeriodCandidates,uniqueResidues},null,2));
