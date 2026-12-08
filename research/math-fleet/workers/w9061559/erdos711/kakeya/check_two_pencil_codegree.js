function main(){
  const C={candidateGroups:0,candidates:0,rankOneGroups:0,rankTwoOutsideThreshold:0,proportionalChecks:0,factorChecks:0,divisorChecks:0,primeGroups:0,primeUniqueChecks:0,graphFamilies:0,cyclicFamilies:0,hugeOffsetFamilies:0,pencilPairs:0,codegreeChecks:0,edgeMomentChecks:0,triangles:0,quadrangles:0,positiveK22:0,failures:0};
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){const t=a%b;a=b;b=t}return a};
  const divisors=n=>{let out=[];for(let d=1;d*d<=n;d++)if(n%d===0){out.push(d);if(d*d!==n)out.push(n/d)}return out};
  const prime=n=>n>=2&&divisors(n).length===2;
  const choose2=n=>n*(n-1)/2;
  const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
  function candidates(k,p,q,w,loA,loB,minPrime=0,maxPrime=0){
    const L=k-1, z=[];
    for(let a=loA;a<loA+k;a++)for(let b=loB;b<loB+k;b++){
      if(!a||!b||a*p===b*q||! (w+a*p)||!(w+b*q))continue;
      for(const r of divisors(gcd(w+a*p,w+b*q))){
        if(r===p||r===q|| (minPrime&&(!(r>minPrime&&r<=maxPrime)||!prime(r))))continue;
        const c=(w+a*p)/r,e=(w+b*q)/r;
        if(Math.max(0,c,e)-Math.min(0,c,e)>L)continue;
        z.push({a,b,r,c,e,R:[e-c,e*a,-c*b]});
      }
    }
    C.candidateGroups++;C.candidates+=z.length;if(minPrime)C.primeGroups++;
    if(!z.length)return z;
    const seed=z[0], [t,A,B]=seed.R, good=Math.max(p,q)>2*L**3*gcd(p,q);
    assert(t!==0&&A!==0&&B!==0,"nonzero seed");
    let rank2=false;const pairs=new Map();
    for(const x of z){
      const {a,b,r,R}=x;
      assert(R[0]*w+R[1]*p+R[2]*q===0,"relation");
      const cr=cross(seed.R,R);if(cr.some(v=>v!==0))rank2=true;
      if(good){
        assert(cr.every(v=>v===0),"rank barrier");C.proportionalChecks++;
        assert((t*a-A)*(t*b-B)===A*B,"factor");C.factorChecks++;
      }
      let key=a+","+b;
      if(!pairs.has(key))pairs.set(key,[]);
      pairs.get(key).push(r);
    }
    if(rank2&&!good)C.rankTwoOutsideThreshold++;
    if(good){
      C.rankOneGroups++;
      assert(pairs.size<=2*divisors(Math.abs(A*B)).length,"pair count");
      for(const [key,rs] of pairs){
        const [a,b]=key.split(",").map(Number);
        assert(rs.length<=divisors(Math.abs(a*p-b*q)).length,"divisor count");C.divisorChecks++;
        if(minPrime&&minPrime**2>(k-1)*maxPrime){assert(rs.length<=1,"prime uniqueness");C.primeUniqueChecks++}
      }
    }
    return z;
  }
  for(let k=3;k<=6;k++)for(let p=2;p<=15;p++)for(let q=p+1;q<=19;q++)for(let w=-12;w<=12;w++){
    candidates(k,p,q,w,-Math.floor(k/2),-Math.floor((k-1)/2));
  }
  for(let k=5;k<=14;k++)for(let j=0;j<8;j++){
    const p=2*(k-1)**3+101+17*j,q=p+1;
    for(let a0=1;a0<=Math.floor(k/2);a0++)for(let b0=1;b0<=Math.floor(k/2);b0++){
      candidates(k,p,q,-a0*p-b0*q,0,0);
      candidates(k,p,q,a0*p+b0*q,-(k-1),-(k-1));
    }
  }
  function graph(rows,k,mod=0n,offset=0n){
    C.graphFamilies++;if(mod)C.cyclicFamilies++;if(offset>10n**20n)C.hugeOffsetFamilies++;
    const L=k-1,n=Math.max(...rows.map(r=>r.d)), norm=x=>mod?((x%mod)+mod)%mod:x;
    const sets=rows.map(r=>new Set(Array.from({length:k},(_,i)=>norm(BigInt(r.start)+BigInt(i*r.d)+offset))));
    const m=rows.length, sites=[...new Set(sets.flatMap(s=>[...s]))];
    const inc=new Map(sites.map(v=>[v,sets.flatMap((s,i)=>s.has(v)?[i]:[])]));
    const meet=Array.from({length:m},()=>Array(m).fill(null));
    let linear=true;
    for(let a=0;a<m;a++)for(let b=a+1;b<m;b++){
      let v=[...sets[a]].filter(x=>sets[b].has(x));if(v.length>1)linear=false;
      if(v.length)meet[a][b]=meet[b][a]=v[0];
    }
    assert(linear,"graph control not linear");
    let sumE=0,sumDisjoint=0,sumE2=0,tri=0,quad=0,tmax=0,degreeC=0,maxH=0;
    const good=(a,b)=>Math.max(rows[a].d,rows[b].d)>2*L**3*gcd(rows[a].d,rows[b].d);
    const allGood=rows.every((_,a)=>rows.every((_,b)=>a===b||good(a,b)));
    const minD=Math.min(...rows.map(r=>r.d)), primeBand=rows.every(r=>prime(r.d))&&minD**2>L*n;
    for(const u of sites){let h=inc.get(u).length;degreeC+=choose2(h);maxH=Math.max(maxH,h)}
    // A global finite divisor upper bound, computed directly for the tiny L^4 range.
    let D=1;for(let i=1;i<=L**4;i++)D=Math.max(D,divisors(i).length);
    let Dn=1;if(!primeBand)for(let i=1;i<=L*n;i++)Dn=Math.max(Dn,divisors(i).length);
    const t0=2*D*Dn;
    for(let i=0;i<sites.length;i++)for(let j=i+1;j<sites.length;j++){
      const u=sites[i],v=sites[j],U=inc.get(u).filter(a=>!sets[a].has(v)),V=inc.get(v).filter(a=>!sets[a].has(u));
      const ed=[];for(const a of U)for(const b of V)if(meet[a][b]!==null)ed.push([a,b]);
      const E=ed.length;C.pencilPairs++;sumE+=E;sumE2+=E*E;
      let disjoint=0,k22=0;
      for(let e=0;e<E;e++)for(let f=e+1;f<E;f++){
        const [a,b]=ed[e],[c,d]=ed[f];
        if(a!==c&&b!==d){disjoint++;if(meet[a][d]!==null&&meet[c][b]!==null)k22++}
      }
      assert(k22%2===0,"K22 opposite edge count");C.positiveK22+=k22/2;sumDisjoint+=disjoint;
      for(const [AA,BB] of [[U,V],[V,U]])for(let a=0;a<AA.length;a++)for(let b=a+1;b<AA.length;b++){
        const x=AA[a],y=AA[b],co=BB.filter(z=>meet[x][z]!==null&&meet[y][z]!==null).length;
        tmax=Math.max(tmax,co);if(good(x,y)){assert(co<=t0,"pencil codegree");C.codegreeChecks++}
      }
      if(allGood){
        assert(E*E<=V.length*E+t0*V.length*U.length*(U.length-1),"edge moment V");
        assert(E*E<=U.length*E+t0*U.length*V.length*(V.length-1),"edge moment U");C.edgeMomentChecks+=2;
      }
    }
    for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++){
      let xs=[meet[a][b],meet[b][c],meet[c][a]];if(xs.every(x=>x!==null)&&new Set(xs).size===3)tri++;
      for(let d=c+1;d<m;d++)for(const order of [[a,b,c,d],[a,b,d,c],[a,c,b,d]]){
        const ys=order.map((x,i)=>meet[x][order[(i+1)%4]]);
        if(ys.every(x=>x!==null)&&new Set(ys).size===4)quad++;
      }
    }
    C.triangles+=tri;C.quadrangles+=quad;
    assert(sumE===L*L*degreeC,"edge identity");
    assert(sumDisjoint===2*quad,"quadrangle identity");
    assert(4*quad<=sumE2,"Q moment");
    if(allGood){assert(3*(k-2)*tri<=t0*sites.length*degreeC,"triangle global");assert(sumE2<=(maxH+Math.sqrt(t0*maxH**3))*L*L*degreeC+1e-6,"Q global")}
  }
  let count=0;
  for(let p=1009;p<7000&&count<45;p+=2)if(prime(p))for(let h=6;h<=120&&count<45;h+=6){
    const q=p+h,r=p+2*h,s=p-h;if(!prime(q)||!prime(r)||!prime(s))continue;
    let k=8,v=2*p+2*q;
    const cand=candidates(k,p,q,-v,0,0,Math.floor(r/2),r);
    assert(cand.some(x=>x.r===r)&&cand.some(x=>x.r===s),"positive prime pencil");
    let rows=[{d:p,start:0},{d:q,start:0},{d:r,start:v-r},{d:s,start:v-s}];
    graph(rows,k);graph(rows,k,BigInt(4*(k-1)*r+31),10n**30n+BigInt(count));count++;
  }
  assert(count===45&&C.positiveK22>0&&C.rankTwoOutsideThreshold>0&&C.rankOneGroups>0,"missing controls");
  return C;
}
console.log(JSON.stringify(main(),null,2));
