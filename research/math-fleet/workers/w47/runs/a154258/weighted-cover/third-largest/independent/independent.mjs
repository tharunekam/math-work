// A154258 finite covering obstruction. All reported bounds are computational.
// Run: node independent.mjs 89 3   or   node independent.mjs 600 1 balanced
// Inputs: ordinary prime cutoff, number of exceptional primes, optional weight search.
function arithmetic() {
  function gcd(a,b) {
    while(b) {
      [a,b]=[b,a%b]
    }
    return a
  }
  function lcm(a,b) {
    return a/gcd(a,b)*b
  }
  function gcdB(a,b) {
    while(b) {
      [a,b]=[b,a%b]
    }
    return a
  }
  function lcmB(a,b) {
    return a/gcdB(a,b)*b
  }
  function frac(n,d) {
    let g=gcdB(n,d);
    return [n/g,d/g]
  }
  function add(a,b) {
    return frac(a[0]*b[1]+a[1]*b[0],a[1]*b[1])
  }
  function sum(a) {
    return a.reduce(add,[0n,1n])
  }
  function cycle(p) {
    let x=0,y=1,out=[];
    do {
      out.push(x);
      [x,y]=[y,(x+y)%p]
    }
    while(x!==0||y!==1);
    return out
  }
  function primes(b) {
    let out=[];
    for(let p=2;p<=b;p++) {
      if(out.every(q=>p%q))out.push(p)
    }
    return out
  }
  const costs=new Map();
  function cost(p,H) {
    let f=cycle(p),T=f.length,G=Number(gcdB(BigInt(T),H)),d=T/G,peak=0,w=new Uint16Array(p),stamp=new Int32Array(p),epoch=0;
    let key=p+':'+G;
    if(costs.has(key))return costs.get(key);
    for(let s=0;s<G;s++)for(let t=0;t<G;t++) {
      epoch++;
      for(let a=s;a<T;a+=G)for(let b=t;b<T;b+=G) {
        let v=(f[a]+f[b]*f[b])%p;
        if(stamp[v]!==epoch) {
          stamp[v]=epoch;
          w[v]=0
        }
        peak=Math.max(++w[v],peak)
      }
    }
    let answer=frac(BigInt(peak),BigInt(d*d));
    costs.set(key,answer);
    return answer
  }
  // Sum the worst residue occupancy across all ordinary periods affected by each prime-power layer.
  function terminal(B,k) {
    let ps=primes(B).slice(1),T=ps.map(q=>cycle(q).length),L=T.reduce((a,b)=>lcmB(a,BigInt(b)),6n),M=L*BigInt(k===1?2:k===2?12:k===3?360:15120),data=[];
    let initial=M;
    for(let p of primes(Math.max(...T))) {
      let ell=BigInt(p);
      for(let pk=ell;initial%pk===0n;pk*=ell) {
        if(6n%pk===0n)continue;
        let H=L;
        while(H%ell===0n)H/=ell;
        H*=pk/ell;
        let remaining=ps.filter((q,i)=>H%BigInt(T[i])!==0n),c=sum(remaining.map(q=>cost(q,H))),v=add(c,frac(BigInt(2*k),ell));
        if(v[0]<v[1]) {
          data.push([p,Number(pk),remaining,c.map(String)]);
          while(M%pk===0n)M/=ell;
          break
        }
      }
    }
    let core=ps.filter((q,i)=>M%BigInt(T[i])===0n);
    return {
      B,k,M:String(M),core,data
    }
  }
  return {
    gcd,lcm,gcdB,lcmB,frac,add,sum,cycle,primes,cost,terminal
  }
}
function factoring(math) {
  const {
    gcdB,primes
  }=math;
  const small=primes(1500).map(BigInt);
  const witnesses=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
  const factorCache=new Map(),primeCache=new Set(),pratt=new Map();
  function power(a,b,m) {
    let v=1n;
    for(a%=m;b;b>>=1n) {
      if(b&1n)v=v*a%m;
      a=a*a%m
    }
    return v
  }
  function probable(n) {
    if(n<2n)return false;
    for(let p of small) {
      if(n===p)return true;
      if(n%p===0n)return false
    }
    let d=n-1n,s=0;
    while(!(d&1n)) {
      d>>=1n;
      s++
    }
    for(let w of witnesses) {
      let y=power(w,d,n);
      if(y===1n||y===n-1n)continue;
      let good=false;
      for(let j=1;j<s;j++) {
        y=y*y%n;
        if(y===n-1n) {
          good=true;
          break
        }
      }
      if(!good)return false
    }
    return true
  }
  function rho(n) {
    for(let c=1n;c<100n;c++) {
      let x=2n,y=2n,g=1n;
      let steps=0;
      while(g===1n&&steps<2e6) {
        let prod=1n;
        for(let j=0;j<48;j++) {
          x=(x*x+c)%n;
          y=(y*y+c)%n;
          y=(y*y+c)%n;
          prod=prod*(x>y?x-y:y-x)%n
        }
        g=gcdB(prod,n);
        steps+=48
      }
      if(g>1n&&g<n)return g
    }
    throw Error('rho failed '+n)
  }
  function factor(n) {
    if(factorCache.has(n))return factorCache.get(n);
    let initial=n,a=[];
    for(let p of small) {
      while(n%p===0n) {
        n/=p;
        a.push(p)
      }
      if(n===1n)break
    }
    if(n>1n) {
      if(probable(n))a.push(n);
      else {
        let q=rho(n);
        a.push(...factor(q),...factor(n/q))
      }
    }
    if(a.reduce((v,p)=>v*p,1n)!==initial)throw Error('factor');
    factorCache.set(initial,a);
    return a
  }
  // Lucas primality certificates validate the factors proposed by the separate factor finder.
  function certify(p) {
    if(primeCache.has(p))return;
    if(p<=1500n) {
      if(!small.includes(p))throw Error('not prime');
      primeCache.add(p);
      return
    }
    let factors=factor(p-1n),wits=[];
    for(let q of new Set(factors)) {
      certify(q);
      let pass=false;
      for(let a=2n;a<500n;a++) {
        if(power(a,p-1n,p)===1n&&gcdB(power(a,(p-1n)/q,p)-1n,p)===1n) {
          wits.push([String(q),factors.filter(z=>z===q).length,String(a)]);
          pass=true;
          break
        }
      }
      if(!pass)throw Error('no witness '+p)
    }
    primeCache.add(p);
    pratt.set(String(p),wits)
  }
  function catalog(M,k=504,lower=157) {
    let F=[0n,1n];
    for(let i=1;i<=k;i++)F.push(F[i]+F[i-1]);
    let qs=new Map(),rows=[];
    for(let i=1;i<=k;i++) {
      if(M%i)continue;
      let g=gcdB(F[i],F[i+1]-1n),v=g,ff=[];
      for(let p of qs.keys()) {
        while(v%p===0n) {
          ff.push(p);
          v/=p
        }
      }
      let extra=factor(v);
      for(let p of extra) {
        if(!qs.has(p))qs.set(p,i);
        certify(p)
      }
      ff.push(...extra);
      if(ff.reduce((a,b)=>a*b,1n)!==g)throw Error('catalog');
      rows.push([i,String(g),ff.map(String)])
    }
    let q=Array.from(qs).filter(([p,T])=>p>=BigInt(lower)).map(([p,T])=>[p.toString(),T]);
    return {
      M,k,lower,candidates:q,rows,certified:primeCache.size,lucas:Object.fromEntries(pratt)
    }
  }
  return {
    catalog
  }
}
function solver(M,includeBlockResponse) {
  const {
    cycle
  }=M;
  // Generate the shared index blocks and every high-occupancy exceptional residue class.
  function make(B,k,par,free,term,cat) {
    const mask=(1n<<64n)-1n;
    let state=47n;
    function next() {
      state=(state+0x9e3779b97f4a7c15n)&mask;
      let z=state;
      z=((z^(z>>30n))*0xbf58476d1ce4e5b9n)&mask;
      z=((z^(z>>27n))*0x94d049bb133111ebn)&mask;
      return z^(z>>31n)
    }
    let S=[],T=[],bid=[];
    for(let block=0;block<128;block++) {
      let s=2+Number(next()%100000000n),t=2+Number(next()%100000000n);
      for(let a=s;a<s+504;a+=2) {
        let os=a%3!==0,ot=t%3!==0;
        if(!(os||ot)||Number(os!==ot)===par)continue;
        S.push(a);
        T.push(t);
        bid.push(block)
      }
    }
    let ps=term.core,rr=ps.map(q=> {
      let f=cycle(q);return Uint16Array.from(S,(s,i)=>(f[s%f.length]+f[T[i]%f.length]**2)%q)
    });
    let idx=S.map(()=>[]),groupN=0,peaks=[];
    for(let [qraw,Z] of cat.candidates) {
      let q=BigInt(qraw),a=0n,b=1n,f=[],f2=[];
      for(let j=0;j<Z;j++) {
        f.push(a);
        f2.push(a*a%q);
        [a,b]=[b,(a+b)%q]
      }
      if(a!==0n||b!==1n)throw Error('T');
      let parts=new Map();
      for(let i=0;i<S.length;i++) {
        let v=(f[S[i]%Z]+f2[T[i]%Z])%q;
        let ids=parts.get(v);
        if(ids===undefined)parts.set(v,[i]);
        else ids.push(i)
      }
      let pk=0;
      for(let ids of parts.values()) {
        if(ids.length>pk)pk=ids.length;
        if(ids.length>free) {
          for(let i of ids)idx[i].push(groupN);
          groupN++
        }
      }
      peaks.push([q,pk])
    }
    peaks.sort((a,b)=>a[0]<b[0]?-1:1);
    let budget=[0,...Array(k).fill(-1e9)],mins=k===1?[2309n]:k===2?[503n,2309n]:k===3?[157n,503n,2309n]:[127n,257n,751n,2309n];
    for(let [q,pk] of peaks) {
      for(let i=k-1;i>=0;i--) {
        if(q>=mins[i])budget[i+1]=Math.max(budget[i+1],budget[i]+pk)
      }
    }
    return {
      S,T,bid,ps,rr,idx,groupN,budget,free
    }
  }
  // Bound one residue per remaining ordinary prime plus the maximum exceptional contributions.
  function solve(data,k,short,limit=1e7) {
    let {
      S,T,bid,ps,rr,idx,groupN,budget,free
    }=data,cap=budget[short],local=2*(k-short);
    let nodes=0,maxDepth=0;
    // Sparse large classes are exact. Every omitted class covers at most free rows.
    function charge(alive,ws) {
      if(!short)return 0;
      let h=new Int32Array(groupN),max=0;
      for(let i=0;i<alive.length;i++) {
        for(let j of idx[alive[i]]) {
          h[j]+=ws[i];
          if(h[j]>max)max=h[j]
        }
      }
      let weights=Int32Array.from(ws).sort(),p=0,p0=0;
      for(let i=1;i<=Math.min(cap,weights.length);i++) {
        let w=weights[weights.length-i];
        p+=w;
        if(i<=free)p0+=w
      }
      return Math.min(p,short*Math.max(max,p0))
    }
    // Each recursive child commits to one possible residue of a pivot ordinary prime.
    function dive(alive,rem,depth) {
      if(++nodes>limit)throw Error('node limit '+limit);
      maxDepth=Math.max(maxDepth,depth);
      let blocks=new Uint16Array(128);
      for(let x of alive)blocks[bid[x]]++;
      let deficit=0;
      for(let c of blocks)deficit+=Math.max(c-local,0);
      if(!deficit)return true;
      let n=alive.length;
      if(!rem.length) {
        if(deficit>cap)return false;
        return deficit<=charge(alive,new Int32Array(n).fill(1))
      }
      let wt=new Int32Array(n).fill(1),loads=new Int32Array(n),total=n,best=-1,ph=[],pos=0,sum=0,iters=depth>=2&&n>=100?33:1;
      for(let it=0;it<iters;it++) {
        best=-1;
        sum=0;
        loads.fill(0);
        for(let z=0;z<rem.length;z++) {
          let j=rem[z],h=new Int32Array(ps[j]),r=rr[j];
          for(let i=0;i<n;i++)h[r[alive[i]]]+=wt[i];
          let mx=0,pi=0;
          for(let i=0;i<h.length;i++) {
            if(h[i]>mx) {
              mx=h[i];
              pi=i
            }
          }
          sum+=mx;
          if(iters>1)for(let i=0;i<n;i++) {
            if(r[alive[i]]===pi)loads[i]++
          }
          if(mx>best) {
            best=mx;
            pos=z;
            ph=h
          }
        }
        if(local) {
          let top=new Int32Array(128*local),which=new Int32Array(128*local);
          for(let i=0;i<n;i++) {
            let off=bid[alive[i]]*local,w=wt[i],at=i;
            for(let j=off;j<off+local;j++) {
              if(w>top[j]) {
                let u=top[j],last=which[j];
                top[j]=w;
                which[j]=at;
                w=u;
                at=last
              }
            }
          }
          for(let j=0;j<top.length;j++) {
            sum+=top[j];
            if(includeBlockResponse&&top[j])loads[which[j]]++
          }
        }
        sum+=charge(alive,wt);
        if(sum<total)return false;
        if(it+1===iters||(!it&&sum>2*total))break;
        let high=0;
        for(let w of wt)high=Math.max(high,w);
        total=0;
        for(let i=0;i<n;i++) {
          let w=it?wt[i]:256;
          if(!loads[i])w+=Math.max(1,Math.floor(w/5));
          if(loads[i]>1)w=Math.max(1,Math.floor(w*5/(4+loads[i])));
          if(high>9000)w=Math.max(1,Math.floor(w/2));
          wt[i]=w;
          total+=w
        }
      }
      let fix=rem[pos],next=rem.filter(j=>j!==fix),threshold=Math.max(1,total-(sum-best));
      for(let a=0;a<ph.length;a++) {
        if(ph[a]<threshold)continue;
        let child=[];
        for(let x of alive)if(rr[fix][x]!==a)child.push(x);
        if(dive(child,next,depth+1))return true
      }
      return false
    }
    let cover=dive(S.map((_,i)=>i),ps.map((_,i)=>i),0);
    return {
      rows:S.length,primes:ps.length,global:cap,local,cover,nodes,maxDepth,large:groupN
    }
  }
  return {
    make,solve
  }
}
const math=arithmetic();
// A cover requires the Cassini union bound to succeed after preserving every proper subset.
function fourOrbits(math,prev) {
  let upper=1440*840,maxJoint=2*4*6*8;
  let ds=[];
  for(let i=1;i<=maxJoint;i++)if(upper%i===0)ds.push(i);
  const prevSet=new Set(prev.map(z=>z.join(',')));
  let result=[];
  function test(a) {
    let total=a.reduce(math.lcm,1);
    if(a.reduce((s,d)=>s+2*(total/d),0)<total)return false;
    for(let j=0;j<4;j++) {
      let r=a.filter((_,i)=>j!==i).map(x=>x/math.gcd(x,a[j])).sort((x,y)=>x-y);
      if(!prevSet.has(r.join(',')))return false
    }
    return true
  }
  for(let i=0;i<ds.length;i++)for(let j=i;j<ds.length;j++)for(let k=j;k<ds.length;k++)for(let t=k;t<ds.length;t++) {
    let a=[ds[i],ds[j],ds[k],ds[t]];
    if(test(a))result.push(a)
  }
  return {
    initial_multiplier:upper,largest_possible_joint:maxJoint,multiplier:result.flat().reduce(math.lcm,1),arrays:result
  }
}

function orbitCatalog(k) {
  if(k===4)return fourOrbits(math,orbitCatalog(3).arrays);
  let U=1;
  for(let j=1;j<=k;j++) {
    let v=1;
    for(let a=1;a<=2*j;a++)v=math.lcm(v,a);
    U*=v
  }
  let div=[];
  for(let d=1;d<=U;d++)if(!(U%d))div.push(d);
  let allowed=[];
  function test(d) {
    for(let mask=0;mask<(1<<k)-1;mask++) {
      let h=1,terms=[];
      for(let j=0;j<k;j++)if(mask>>j&1)h=math.lcm(h,d[j]);
      for(let j=0;j<k;j++)if(!(mask>>j&1))terms.push(math.frac(BigInt(2*math.gcd(h,d[j])),BigInt(d[j])));
      let a=math.sum(terms);
      if(a[0]<a[1])return false
    }
    return true
  }
  function visit(d,start) {
    if(d.length===k) {
      if(test(d))allowed.push([...d]);
      return
    }
    for(let j=start;j<div.length;j++) {
      d.push(div[j]);
      visit(d,j);
      d.pop()
    }
  }
  visit([],0);
  let multiplier=allowed.flat().reduce(math.lcm,1);
  return {
    initial_multiplier:U,multiplier,arrays:allowed
  }
}
// Assemble the period proof, restoration fractions and factored short-period catalog.
function meta(B,k) {
  const orb=orbitCatalog(k);
  if(orb.multiplier!==(k===1?2:k===2?12:k===3?360:15120))throw Error('multiplier');
  const t=math.terminal(B,k),qs=math.primes(B).slice(1),rem=new Set(qs),M=BigInt(t.M),rest=[];
  for(const [ell,pk,group] of t.data) {
    const g=group.filter(q=>rem.has(q));
    if(!g.length)continue;
    let H=Array.from(rem).filter(q=>!g.includes(q)).reduce((L,q)=>math.lcmB(L,BigInt(math.cycle(q).length)),math.lcmB(6n,M));
    let costs=g.map(q=>[q,math.cost(q,H)]),total=math.sum(costs.map(r=>r[1]));
    if(total[0]>=total[1])throw Error('restore');
    rest.push( {
      group:g,stride:String(H),costs:costs.map(([p,r])=>[p,r.map(String)]),total:total.map(String)
    });
    for(let p of g)rem.delete(p)
  }
  if([...rem].join()!==t.core.join())throw Error('bad core');
  const minimum=k===1?[2309]:k===2?[503,2309]:k===3?[157,503,2309]:[127,257,751,2309];
  const short=factoring(math).catalog(Number(M),504,minimum[0]);
  return {
    bound:B,exceptions:k,minimum_prime_factors:minimum,orbit_restriction:orb,terminal:t,ordinary_restoration:rest,short_periods:short
  };
}
function paritySteps(data,par,balanced) {
  const {
    bound:B,exceptions:k,terminal:t,short_periods:c
  }=data,sol=solver(math,balanced),d=sol.make(B,k,par,32,t,c),out=[];
  for(let h=0;h<=k;h++) {
    const r=sol.solve(d,k,h);
    if(r.cover)throw Error('finite cover found at '+[B,k,par,h]);
    out.push( {
      parity:par,short_period_count:h,...r
    })
  }
  return out
}
function main(B,k,balanced) {
  if(!Number.isInteger(B)||B<3||B>2300||![1,2,3,4].includes(k))throw Error('Expected prime cutoff B in [3,2300] and one to four exceptional primes.');
  let c=meta(B,k);
  if(balanced)c.weighted_block_response=true;
  return {
    ...c,checks:[...paritySteps(c,0,balanced),...paritySteps(c,1,balanced)]
  }
}
if(process.argv[4]!==undefined&&process.argv[4]!=="balanced")throw Error("Unknown weight-search option");
console.log(JSON.stringify(main(Number(process.argv[2]),Number(process.argv[3]),process.argv[4]==="balanced"),null,2));
