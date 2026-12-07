"use strict";
// Independent outer-pair replay for the four-pattern denominator obstruction.

function primeCount(n) {
  const cut=Math.floor(Math.sqrt(n)), small=new Uint8Array(cut+1), primes=[];
  for(let p=2;p<=cut;p++) {if(small[p])continue;primes.push(p);for(let j=p*p;j<=cut;j+=p)small[j]=1;}
  const last=Math.floor((n-1)/6), block=new Uint8Array(1<<19);
  let count=0,sum=0n;
  for(let first=1;first<=last;first+=block.length) {
    const size=Math.min(block.length,last-first+1), end=first+size;
    block.fill(0,0,size);
    for(const p of primes) {
      if(p<5)continue;
      const squareIndex=(p*p-1)/6;
      if(squareIndex>=end)break;
      let start=squareIndex;
      if(start<first)start+=Math.ceil((first-start)/p)*p;
      for(let i=start-first;i<size;i+=p)block[i]=1;
    }
    let segmentSum=0;for(let i=0;i<size;i++)if(!block[i]){count++;segmentSum+=6*(first+i)+1}
    sum+=BigInt(segmentSum);
  }
  return {inclusive_upper:n,count,sum:String(sum)};
}

function countRare(limit) {
  const root=7*13*19, maxP=Math.floor(limit/root), sieved=new Uint8Array(maxP+1), split=[];
  for(let p=2;p<=maxP;p++)if(!sieved[p]){
    if(p%3===1)split.push(p);
    if(p*p<=maxP)for(let j=p*p;j<=maxP;j+=p)sieved[j]=1;
  }
  const upto=Array(7).fill(0), radicals=Array(7).fill(0);
  function walk(i,n,k){
    for(let j=i;j<split.length;j++){
      const p=split[j], m=n*p;
      if(m>limit)break;
      const depth=k+1;
      if(depth<4 && m*p**(4-depth)>limit)break;
      if(depth>=4){upto[depth]+=Math.floor(limit/m);radicals[depth]++}
      if(depth<6 && m*p<limit)walk(j+1,m,depth);
    }
  }
  walk(0,1,0);
  return {inclusive_upper:limit,tuple_sums:upto.slice(4),radical_counts:radicals.slice(4),total:upto[4]-4*upto[5]+10*upto[6]};
}

function checkOuter(cap, aLo=0, aHi=cap, bLo=0, bHi=cap) {
  const D=721, E=35929, row=[2,9,33,15,16,34], limitP=Math.floor(cap/(7*13*19));
  const flag=new Uint8Array(limitP+1), split=[];
  for(let p=2;p<=limitP;p++)if(!flag[p]){
    if(p%3===1)split.push(p);
    if(p*p<=limitP)for(let j=p*p;j<=limitP;j+=p)flag[j]=1;
  }
  const limM=Math.floor(cap/(7*13*19*31)), co=[null];
  for(let m=1;m<=limM;m++){
    let r=m, inert=1, spl=[];
    for(let p=2;p*p<=r;p++)if(r%p===0){
      let t=1;do{r/=p;t*=p}while(r%p===0);
      if(p%3===1)spl.push([p,t]);else inert*=t;
    }
    if(r>1){if(r%3===1)spl.push([r,r]);else inert*=r}
    co.push({inert,spl});
  }
  const trialPrimes=[5,11,17,23,29,41,47,53,59,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151];
  const filters=trialPrimes.map(p=>{
    const have=new Uint8Array(p*p), table=new Uint8Array(p*p);
    for(let h=0;h<p;h++)for(let x=0;x<p;x++){
      const d=((3*x*x+3*x*h+h*h)*h)%p;
      have[h*p+d]=1;
    }
    for(let r=0;r<p;r++){
      const d=(E*(r*r*r%p))%p;
      for(let h=0;h<p;h++)table[r*p+h]=have[h*p+d];
    }
    return table;
  });
  const eFactors=[19,31,61], freeDivs=Array.from({length:8},(_,mask)=>{
    let ds=[1];
    for(let i=0;i<3;i++)if((mask&(1<<i))===0){
      const s=ds.length;for(let j=0;j<s;j++)ds.push(ds[j]*eFactors[i]);
    }
    return ds.sort((a,b)=>a-b)
  });
  const scale=100000, L=Math.floor(Math.cbrt(E)*scale), bigE=BigInt(E), bigD=BigInt(D);
  if(!(BigInt(L)**3n<bigE*BigInt(scale)**3n && BigInt(L+1)**3n>bigE*BigInt(scale)**3n))throw Error('reference bound');
  const traceDenominators=[53599,107198,160797,375193,482391,1018381,1983163,2407243,85276009,767484081,31569811];
  const traces=new Map();
  for(const q of traceDenominators)if(q<=cap)traces.set(q,[]);
  const P=new Float64Array(8), Pw=new Float64Array(8), mult=new Float64Array(8);
  const res=Array.from({length:2},()=>({q:0,h:0,survivors:[],filter_survivors:0,positive_xz:0,reduced_positive_xz:0,integer_columns:0,new_columns:0,pairs:[]}));
  function iroot(n,k){
    if(n<2n)return n;
    const K=BigInt(k);
    let x=1n<<BigInt(Math.ceil(n.toString(2).length/k));
    for(;;){const t=((K-1n)*x+n/(x**(K-1n)))/K;if(t>=x)return x;x=t}
  }
  function gcd(x,y){while(y!==0n){const t=x%y;x=y;y=t}return x}
  function validate(q,h,st,trace){
    st.h++;if(trace)trace.push(h);
    for(let i=0;i<trialPrimes.length;i++){
      const p=trialPrimes[i];
      if(!filters[i][(q%p)*p+(h%p)])return;
    }
    st.filter_survivors++;
    const Q=BigInt(q), H=BigInt(h), power=Q**3n, gap=bigE*power;
    if(gap%H!==0n || H**3n>=gap)throw Error('divisor outside range');
    const n=4n*(gap/H)-H*H;
    const entry={q,h,four_gap_over_h_minus_h_squared:String(n),floor_sqrt_n_over_3:null};
    st.survivors.push(entry);
    if(n%3n!==0n)return;
    const t=iroot(n/3n,2);
    entry.floor_sqrt_n_over_3=String(t);
    if(t*t!==n/3n || t<=H || (t-H)%2n!==0n)return;
    const x=(t-H)/2n,z=x+H;
    if(z**3n-x**3n!==gap)throw Error('cube-pair equation');
    st.positive_xz++;
    const reduced=gcd(Q,gcd(x,z))===1n;if(reduced)st.reduced_positive_xz++;
    const cube=x**3n+bigD*power, y=iroot(cube,3);
    const hit=y**3n===cube;
    if(hit){st.integer_columns++;if(reduced&&new Set([...row.map(a=>String(BigInt(a)*Q)),String(x),String(y),String(z)]).size===9)st.new_columns++}
    st.pairs.push({q,h,x:String(x),z:String(z),reduced,y_if_cube:hit?String(y):null});
  }
  function explore(q,s,I,st){
    const hmax=33*q, ei=(q%19===0?1:0)|(q%31===0?2:0)|(q%61===0?4:0);
    const ds=freeDivs[ei], trace=traces.get(q);
    const base=I*I*I/(q%3===0?3:1);
    if(base>=hmax)return;
    for(let j=0;j<s;j++)mult[j]=Pw[j]**3*(E%P[j]===0?P[j]:1);
    function choose(first,prod,k){
      for(let j=first;j<s;j++){
        const v=prod*mult[j];if(v>=hmax)continue;
        for(const d of ds){
          const h=v*d;if(h>=hmax)break;
          // The scaled bounds are exact integers below 2^53 throughout.
          if(h*scale> L*q && (h*scale>=(L+1)*q || BigInt(h)**3n>=bigE*BigInt(q)**3n))break;
          validate(q,h,st,trace);
        }
        if(k+1<s-3)choose(j+1,v,k+1);
      }
    }
    choose(0,base,0);
  }
  for(let i=0;i<split.length;i++){
    const a=split[i];if(a>aHi||a**4>cap)break;if(a<aLo)continue;
    for(let j=i+1;j<split.length;j++){
      const b=split[j], ab=a*b;if(b>bHi||ab*b*b>cap)break;if(b<bLo)continue;
      for(let k=j+1;k<split.length;k++){
        const c=split[k], abc=ab*c;if(abc*c>cap)break;
        for(let ell=k+1;ell<split.length;ell++){
          const d=split[ell], r=abc*d;if(r>cap)break;
          const maxM=Math.floor(cap/r);
          for(let m=1;m<=maxM;m++){
            const meta=co[m];let s=4, ok=true;
            P[0]=Pw[0]=a;P[1]=Pw[1]=b;P[2]=Pw[2]=c;P[3]=Pw[3]=d;
            for(const [p,t] of meta.spl){
              if(p===a)Pw[0]*=t;else if(p===b)Pw[1]*=t;else if(p===c)Pw[2]*=t;else if(p===d)Pw[3]*=t;
              else if(p<d){ok=false;break}else{P[s]=p;Pw[s]=t;s++}
            }
            if(!ok)continue;
            const q=r*m,st=res[q<=100000000?0:1];st.q++;
            explore(q,s,meta.inert,st);
          }
        }
      }
    }
  }
  return {res,traces:[...traces].map(([q,hs])=>[q,hs.sort((a,b)=>a-b)])};
}

function exhaustiveDivisors(q) {
  const Q=BigInt(q), E=35929n;
  function factor(n) {
    const map=new Map();
    for(let p=2;p*p<=n;p++)while(n%p===0){map.set(p,(map.get(p)||0)+1);n/=p}
    if(n>1)map.set(n,(map.get(n)||0)+1);
    return map;
  }
  const factors=factor(q), gapFactors=factor(Number(E));
  for(const [p,e] of factors)gapFactors.set(p,3*e+(gapFactors.get(p)||0));
  const gap=E*Q**3n, vals=[], fs=[...gapFactors], chosen=[];
  function visit(i,h){
    if(h**3n>=gap)return;
    if(i===fs.length){
      let a=0,b=0;
      for(let k=0;k<fs.length;k++){
        const [p,v]=fs[k];
        if(!factors.has(p))continue;
        if(chosen[k]!==0){
          if(chosen[k]!==v-(p===3?1:0))return;
          if(p%3===1)a++;
        }else{
          if(p%3!==1)return;
          b++;
        }
      }
      if(a>=1&&b>=3)vals.push(Number(h));
      return;
    }
    const [p,e]=fs[i];let w=h;
    for(let j=0;j<=e&&w**3n<gap;j++,w*=BigInt(p)){chosen[i]=j;visit(i+1,w)}
  }
  visit(0,1n);return vals.sort((a,b)=>a-b);
}

function main(){
  const cap=1000000000, cut=100000000;
  const prime_counts=[primeCount(cut),primeCount(cap)];
  const radical_counts=[countRare(cut),countRare(cap)];
  const {res,traces}=checkOuter(cap);
  if(res[0].q!==radical_counts[0].total || res[0].q+res[1].q!==radical_counts[1].total)
    throw Error("inclusion-exclusion mismatch");
  for(const [q,observed] of traces){
    if(JSON.stringify(observed)!==JSON.stringify(exhaustiveDivisors(q)))
      throw Error("full-divisor fixture mismatch at "+q);
  }
  const comparisons=res.flatMap(a=>a.survivors.map(s=>{
    const n=BigInt(s.four_gap_over_h_minus_h_squared),t=BigInt(s.floor_sqrt_n_over_3);
    const lower=n-3n*t*t,upper=3n*(t+1n)**2n-n;
    if(lower<=0n||upper<=0n)throw Error("inconclusive comparison");
    return [s.q,s.h,String(t),String(lower),String(upper)];
  }));
  return {cut,cap,prime_counts,radical_counts,outer_gap:35929,inner_gap:721,
    ranges:res,independently_checked_divisors:traces,consecutive_square_comparisons:comparisons};
}

if(require.main===module)console.log(JSON.stringify(main(),null,2));
