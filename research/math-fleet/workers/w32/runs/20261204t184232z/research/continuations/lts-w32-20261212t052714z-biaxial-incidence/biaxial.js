function runBiaxial() {
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
  const abs=a=>a<0n?-a:a, max=(a,b)=>a>b?a:b;
  const mod=(a,b)=>((a%b)+b)%b;
  function egcd(a,b){if(!b)return [a,1n,0n];const [d,x,y]=egcd(b,a%b);return [d,y,x-(a/b)*y]}
  function check(b,msg){if(!b)throw Error(msg)}
  function build(groups, control){
    const g=groups.length,H=1<<g;
    const G=groups.map(([p,q,k])=>[BigInt(p),BigInt(q),k]);
    const T=G.reduce((t,[p,q])=>t*p*q,1n);
    const Rmin=G.reduce((t,[p,q])=>t*(p<q?p:q),1n);
    const r=(word,blue)=>{
      let v=[0n,0n];
      G.forEach(([p,q,k],i)=>{
        const b=BigInt((word>>i)&1);
        for(const [m,c] of [[p,b],[q,blue?1n-b:b]]){
          const w=T/m;
          const [,iv]=egcd(w,m);
          v[k]+=c*w*mod(iv,m);
        }
      });return v.map(x=>mod(x,T));
    };
    const ar=Array.from({length:H},(_,i)=>r(i,false)),br=Array.from({length:H},(_,i)=>r(i,true));
    const dirs=[0,1].map(axis=>{
      let h=[1n,1n],count=1;
      G.forEach(([p,q,k])=>{h[k]*=p;if(k===axis){h[k]*=q;count*=2}});
      check(gcd(...h)===1n,"primitive direction");
      return {h,count};
    });
    const dot=(a,b)=>a[0]*b[0]+a[1]*b[1];
    const key=p=>p.join(",");
    const norm=(a,b)=>((a[0]-b[0])**2n+(a[1]-b[1])**2n);
    const A=[],B=[],selected=[];
    let NA=0n,NB=0n;
    for(let t=0;t<H;t++){
      let rowsA=[],rowsB=[],used=new Set();
      for(let l=0;l<dirs.length;l++){
        const {h,count}=dirs[l],perp=[-h[1],h[0]];
        const [d,x,y]=egcd(...h);check(d===1n,"bezout");
        for(let j=1;j<=count/2;j++)for(const sign of [-1n,1n]){
          let z=h.map(v=>sign*BigInt(j)*v);
          rowsB.push({t,l,j,sign,z,p:z.map((v,k)=>br[t][k]+T*v)});
        }
        let elig=0;
        for(let b=0;b<H;b++){
          let delta=br[b].map((v,k)=>v-ar[t][k]),rhs=dot(h,delta);
          if(rhs%T)continue;
          elig++;rhs/=T;
          let z=[x*rhs,y*rhs],step=-dot(z,perp)/dot(perp,perp);
          z=z.map((v,k)=>v+step*perp[k]);
          while(used.has(key(z)))z=z.map((v,k)=>v+perp[k]);
          used.add(key(z));
          if(control)z=z.map(v=>v+1n);
          const p=z.map((v,k)=>ar[t][k]+T*v);
          rowsA.push({t,l,b,z,p});
        }
        check(elig===count,"tag eligibility");
      }
      check(new Set(rowsA.map(v=>key(v.p))).size===rowsA.length,"A unique");
      check(new Set(rowsB.map(v=>key(v.p))).size===rowsB.length,"B unique");
      const span=rows=>[0,1].reduce((m,k)=>{
        let a=rows.map(v=>v.z[k]);return max(m,a.reduce(max)-a.reduce((u,v)=>u<v?u:v))
      },0n);
      NA=max(NA,span(rowsA));NB=max(NB,span(rowsB));
      A.push(...rowsA);B.push(...rowsB);
    }
    check(A.length===B.length&&new Set([...A,...B].map(v=>key(v.p))).size===A.length+B.length,"balanced disjoint");
    const n=A.length,K=new Set();let content=0n,coll=0,selectedCount=0,minPin=n,maxPin=1,cap=0n,eligiblePairCount=0,maxEligible=0;
    const Bgroups=Array.from({length:H},(_,t)=>B.filter(b=>b.t===t));
    const actualPairs=new Map();
    for(const a of A){
      const pin=new Map();
      for(let j=0;j<B.length;j++){
        const b=B[j],N=norm(a.p,b.p);K.add(N);content=gcd(content,N);
        let D=1n;
        G.forEach(([p,q],i)=>D*=((a.t>>i)&1)===((b.t>>i)&1)?p:q);
        check(gcd(N,T)===D&&N%(D*D)===0n,"exact support");
        const prev=pin.get(N)||[];
        for(const i of prev){
          check(B[i].t===b.t,"tag separation");
          const id=i+","+j;actualPairs.set(id,(actualPairs.get(id)||0)+1);coll++;
        }
        prev.push(j);pin.set(N,prev);maxPin=Math.max(maxPin,prev.length);
      }
      minPin=Math.min(minPin,pin.size);
      for(let j=1;j<=dirs[a.l].count/2;j++){
        const m=Bgroups[a.b].filter(b=>b.l===a.l&&b.j===j);
        check(m.length===2,"symmetric pair");
        if(norm(a.p,m[0].p)===norm(a.p,m[1].p))selectedCount++;
        else check(control,"designated exact collision");
      }
    }
    for(let i=0;i<B.length;i++)for(let j=i+1;j<B.length;j++){
      if(B[i].t!==B[j].t)continue;
      let h=B[j].z.map((v,k)=>v-B[i].z[k]);const d=gcd(...h);h=h.map(v=>v/d);
      let E=1;
      for(const [p,q,k] of G) E*=Number(h[k]%p===0n)+Number(h[k]%q===0n);
      const seen=actualPairs.get(i+","+j)||0;
      const J=max(abs(h[0]),abs(h[1]));
      const thisCap=BigInt(E)*(1n+NA/J);
      check(BigInt(seen)<=thisCap,"cross-tag line cap");
      if(E){check(h[0]!==0n&&h[1]!==0n,"no axis secant");check(BigInt(E)*Rmin<=abs(h[0]*h[1]),"product capacity");eligiblePairCount++;maxEligible=Math.max(maxEligible,E)}
      cap+=thisCap;
    }
    check(BigInt(coll)<=cap,"total collision cap");
    check(BigInt(K.size)*(BigInt(n*n)+2n*cap)>=BigInt(n)**3n,"energy lower bound");
    return {groups,control,n,K:K.size,edges:n*n,coll,selectedCount,minPin,maxPin,eligiblePairCount,maxEligible,cap:String(cap),T:String(T),Rmin:String(Rmin),NA:String(NA),NB:String(NB),content:String(content)};
  }
  const cases=[
    [[5,13,0],[17,29,1]],
    [[5,13,0],[17,29,0],[37,41,1]],
    [[5,13,0],[17,29,1],[37,41,1]],
    [[5,13,0],[17,29,0],[37,41,1],[53,61,1]],
    [[5,13,0],[17,29,0],[37,41,0],[53,61,1],[73,89,1]],
    [[5,13,0],[17,29,0],[37,41,0],[53,61,1],[73,89,1],[97,101,1]],
    [[101,109,0],[1009,1013,1]],
    [[5,13,0],[17,29,1],[1009,1013,0],[10037,10061,1]]
  ];
  return cases.flatMap(G=>[build(G,false),build(G,true)]);
}
console.log(JSON.stringify(runBiaxial(),null,2));
