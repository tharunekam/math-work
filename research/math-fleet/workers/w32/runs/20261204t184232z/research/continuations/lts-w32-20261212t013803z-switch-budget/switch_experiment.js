function experiment(){
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k};
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
  const primes=(start,count)=>{let a=[];for(let p=start+(1-start%4+4)%4;a.length<count;p+=4){if(p<5)continue;let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break}if(ok)a.push(p)}return a};
  const all=g=>Array.from({length:1<<g},(_,i)=>i);
  const code=(g,checks,syndrome)=>all(g).filter(w=>checks.every((c,i)=>(pop(w&c)&1)==((syndrome>>i)&1)));
  const local=(t,c,b)=>t==='X'?[b,0]:t==='Y'?[0,b]:((t==='P')===(c===0))?[b,b]:[1-b,b];
  function build(ps,types,aa,bb){
    const g=ps.length,p=ps.map(BigInt),Q=p.reduce((a,b)=>a*b,1n),w=p.map(x=>Q/x);
    let P=0,M=0,H=0;for(let i=0;i<g;i++){if(types[i]==='P')P|=1<<i;else if(types[i]==='M')M|=1<<i;else H|=1<<i}
    const C=P|M,prod=all(g).map(s=>p.reduce((v,x,i)=>s&(1<<i)?v*x:v,1n)),PC=prod[C],NC=p.reduce((v,x,i)=>C&(1<<i)?v+PC/x:v,0n);
    const coords=(words,c)=>words.map(u=>{let x=0n,y=0n;for(let i=0;i<g;i++){let a=local(types[i],c,(u>>i)&1);x+=BigInt(a[0])*w[i];y+=BigInt(a[1])*w[i]}return {u,x,y}});
    return {g,p,Q,w,P,M,H,C,prod,PC,NC,A:coords(aa,0),B:coords(bb,1)};
  }
  const dist=(a,b)=>(a.x-b.x)**2n+(a.y-b.y)**2n;
  const fast=(ps,types,aa,bb)=>{const {A,B}=build(ps,types,aa,bb),s=new Set;for(const a of A)for(const b of B)s.add(dist(a,b));return s.size};
  function audit(name,ps,types,aa,bb){
    const {g,p,Q,w,P,M,H,C,prod,PC,NC,A,B}=build(ps,types,aa,bb),n=A.length;
    assert(n===B.length&&n>0&&C!==0,'balance');
    assert(new Set([...A,...B].map(a=>a.x+','+a.y)).size===2*n,'disjoint');
    const palette=new Map, signatures=new Set;let residues=0,high=0,veryhigh=0,collisionPairs=0,sharedActiveCollisionPairs=0,weightedPairChecks=0,maxPin=0,minPin=Infinity,maxHighFiber=0,gcdD=0n,maxR2=0n;
    for(const a of [...A,...B]){const r=a.x*a.x+a.y*a.y;if(r>maxR2)maxR2=r}
    for(const [aa,bb,side] of [[A,B,0],[B,A,1]])for(const a of aa){
      const pin=new Map;
      for(const b of bb){
        const D=dist(a,b),T=(a.u^b.u)&H,L=C|T;
        assert(D>0n,'zero');
        if(side===0){
          palette.set(D,(palette.get(D)||0)+1);gcdD=gcd(gcdD,D);signatures.add(L);
          for(let i=0;i<g;i++){assert(D%p[i]===(L&(1<<i)?w[i]**2n%p[i]:0n),'residue');residues++}
          if(prod[T]>=PC)high++;
          if(prod[T]>NC*NC)veryhigh++;
        }
        if(!pin.has(D))pin.set(D,[]);pin.get(D).push({b,T,L});
      }
      minPin=Math.min(minPin,pin.size);
      for(const [D,F] of pin){
        maxPin=Math.max(maxPin,F.length);
        const {T,L}=F[0];
        assert(F.every(x=>x.T===T),'support fiber');
        if(prod[T]>=PC&&NC<PC){assert(F.length<=4,'Plotkin');maxHighFiber=Math.max(maxHighFiber,F.length)}
        if(prod[T]>NC*NC)assert(F.length===1,'injectivity threshold');
        if(!P||!M){assert(F.length<=2,'single orientation');if(T)assert(F.length===1,'shared pin injective')}
        if(P&&M)assert(F.length<=2**Math.min(pop(P),pop(M)),'orientation projection cap');
        for(let i=0;i<F.length;i++)for(let j=0;j<i;j++){
          const b=F[i].b,b1=F[j].b,S=b.u^b1.u,PS=prod[S];
          assert(S&&!(S&H),'switch set');
          assert(prod[L]*PC*PC<=NC*NC*PS**3n,'weighted switch bound');
          collisionPairs++;if(T)sharedActiveCollisionPairs++;
          if(P&&M)assert((S&P)&&(S&M),'both orientations switch');
          const dx=b.x-b1.x,dy=b.y-b1.y,base=Q/PS;
          assert(dx%base===0n&&dy%base===0n&&dx!==0n&&dy!==0n,'nonzero change');
          for(let k=0;k<g;k++)if((L&~S)&(1<<k)){
            const x=a.x-b.x,y=a.y-b.y;
            if(x%p[k]!==0n)assert(dx%(p[k]*p[k])===0n,'x p squared');
            else {assert(y%p[k]!==0n,'active y');assert(dy%(p[k]*p[k])===0n,'y p squared')}
            weightedPairChecks++;
          }
        }
      }
    }
    return {name,primes:ps,types,n,checks:[aa.length,bb.length],K:palette.size,supports:signatures.size,minPin,maxPin,maxGlobalFiber:Math.max(...palette.values()),highEdges:high,veryHighEdges:veryhigh,maxHighFiber,collisionPairsBothColors:collisionPairs,sharedActiveCollisionPairs,unchangedRowChecks:weightedPairChecks,residues,gcd:gcdD.toString(),Q:Q.toString(),maxRadiusSquared:maxR2.toString(),RcompLessThanOne:NC<PC};
  }
  const cases=[];
  const p6=primes(5,6),p8=[...primes(29,3),...primes(1000,3),...primes(100000,2)],p10=[...primes(13,4),...primes(2000,3),...primes(200000,3)];
  for(const [ps,types] of [[p6,'PPPMXY'],[p6,'PPPXXX'],[p6,'PMXXYY'],[p6,'PPPMMM'],[p8,'PPMMXXYY'],[p8,'PMXXXYYY'],[p8,'PPPPXXYY']])cases.push(audit('full',ps,types,all(ps.length),all(ps.length)));
  for(const [ps,types,checks] of [[p8,'PPMMXXYY',[0x33,0xcc]],[p8,'PPMMXXYY',[0x0f,0xf0]],[p8,'PPMMXXYY',[0x55,0xaa]],[p8,'PMXXXYYY',[0x33,0xcc]],[p10,'PPPMMMXXYY',[0x249,0x192,0x36c]]]){
    for(let s=0;s<2;s++)cases.push(audit('affine-code '+checks.join(',')+' coset '+s,ps,types,code(ps.length,checks,0),code(ps.length,checks,s)));
  }
  // Deterministic finite search, independent constraints (not an optimality certificate).
  let state=66132;const rng=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state};
  const trials=[];const seen=new Set;while(trials.length<48){
    const a=1+rng()%255,b=1+rng()%255;if(a===b||pop(a)<2||pop(b)<2||pop(a^b)<2)continue;
    const s=rng()%4,key=[a,b,s].join(',');if(seen.has(key))continue;seen.add(key);
    const A=code(8,[a,b],0),B=code(8,[a,b],s);assert(A.length===64&&B.length===64,'code rank');
    trials.push({checks:[a,b],syndrome:s,K:fast(p8,'PPMMXXYY',A,B)});
  }
  const sorted=[...trials].sort((a,b)=>a.K-b.K);
  for(const [name,t] of [['search minimum',sorted[0]],['search maximum',sorted.at(-1)]])cases.push(audit(name+' '+t.checks.join(',')+' coset '+t.syndrome,p8,'PPMMXXYY',code(8,t.checks,0),code(8,t.checks,t.syndrome)));
  return {research_only:true,cases,trials,totals:{edges:cases.reduce((a,c)=>a+c.n*c.n,0),residues:cases.reduce((a,c)=>a+c.residues,0),collisionPairsBothColors:cases.reduce((a,c)=>a+c.collisionPairsBothColors,0),sharedActiveCollisionPairs:cases.reduce((a,c)=>a+c.sharedActiveCollisionPairs,0),unchangedRowChecks:cases.reduce((a,c)=>a+c.unchangedRowChecks,0)},searchBest:sorted[0],searchWorst:sorted.at(-1)};
}
console.log(JSON.stringify(experiment(), null, 2));
