function experiment() {
  const abs=x=>x<0n?-x:x;
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[0],-a[1]], sub=(a,b)=>add(a,neg(b)), conj=a=>[a[0],-a[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], scale=(a,k)=>[a[0]*k,a[1]*k], norm=a=>a[0]*a[0]+a[1]*a[1], l1=a=>abs(a[0])+abs(a[1]), prod=a=>a.reduce(mul,[1n,0n]), sum=a=>a.reduce(add,[0n,0n]);
  const mod=(a,m)=>(a%m+m)%m;
  const inv=(a,m)=>{let [r,s,t,u]=[mod(a,m),m,1n,0n];while(s){let q=r/s;[r,s]=[s,r-q*s];[t,u]=[u,t-q*u]}if(r!==1n)throw Error("noninvertible");return mod(t,m)};
  const prime=p=>{if(p<2n)return false;for(let i=2n;i*i<=p;i++)if(p%i===0n)return false;return true};
  const assert=(x,msg)=>{if(!x)throw Error(msg)};
  function setup(b,localBound,high){
    const z=Array.from({length:b},(_,j)=>[BigInt(j+1),BigInt((j+1)**2+1)]);
    let M=2n;
    for(let j=0;j<b;j++)for(let k=0;k<b;k++){
      if(j!==k)M=lcm(M,norm(sub(z[j],z[k])));
      M=lcm(M,norm(sub(z[j],conj(z[k]))));
    }
    let T=1n, modulus=M, primes=[];
    for(let j=0;j<b;j++){
      let p=BigInt((j<Math.ceil(b/2)?1009:100003)+200*j);
      while(p%4n!==1n||!prime(p)||M%p===0n||primes.includes(p))p++;
      let r=1n;while((r*r+1n)%p!==0n)r++;
      let residue=mod(M*(z[j][0]+r*z[j][1]),p);
      T+=mod((residue-T)*inv(modulus,p),p)*modulus;modulus*=p;primes.push(p);
    }
    let maxz=z.reduce((a,x)=>a>l1(x)?a:l1(x),0n);
    let C=BigInt(b)*localBound*z.reduce((a,x)=>a*(1n+l1(x)),1n);
    let bound=M*(maxz+2n)+100n*BigInt(b)*localBound;
    if(high&&M*(2n+2n*C*C)>bound)bound=M*(2n+2n*C*C);
    if(T<=bound)T+=((bound-T)/modulus+1n)*modulus;
    const g=z.map(x=>sub([T,0n],scale(x,M)));
    const G=prod(g), w=g.map((_,j)=>prod(g.filter((_,k)=>k!==j))), P=norm(G);
    for(let j=0;j<b;j++){
      assert(norm(g[j])%primes[j]===0n,"active prime");
      for(let k=0;k<j;k++)assert(gcd(norm(g[j]),norm(g[k]))===1n,"coprime norms");
      assert(gcd(g[j][0],g[j][1])===1n,"primitive block");
    }
    return {z,M,T,g,G,w,P,primes};
  }
  function metrics(A,B,P,witness){
    const ka=new Set(A.map(x=>x.join(","))),kb=new Set(B.map(x=>x.join(",")));
    assert(ka.size===A.length&&kb.size===B.length&&A.length===B.length,"distinct balance");
    for(const x of ka)assert(!kb.has(x),"disjoint");
    let K=new Set(),min=0n,max=0n,dg=0n,pinned=0;
    const bins=[];
    for(const a of A){
      const f=new Map();
      for(const b of B){const L=norm(sub(a,b));K.add(L);f.set(L,(f.get(L)||0)+1)}
      let m=0;for(const v of f.values())if(v>m)m=v;
      if(m>pinned)pinned=m;bins.push(m);
    }
    let h=0n,modulus=(1n<<127n)-1n;
    const sorted=[...K].sort((a,b)=>a<b?-1:a>b?1:0);
    for(const L of sorted){h=(h*1000003n+L)%modulus;dg=gcd(dg,L)}
    min=sorted[0];max=sorted[sorted.length-1];
    assert(dg===1n,"primitive palette");
    const rad=[...A,...B].reduce((m,x)=>norm(x)>m?norm(x):m,0n);
    assert(rad<P,"subperiod");
    return {n:A.length,K:K.size,edges:A.length*B.length,hash:h.toString(),min:min.toString(),max:max.toString(),gcd:dg.toString(),subperiod:rad<P,max_pin_A:pinned,min_pin_A:Math.min(...bins),witness:witness||0};
  }
  function tri(b,high){
    const s=setup(b,2n,high);let A=[],B=[];
    function walk(j,p,c){if(j===b){(c%2?B:A).push(p);return}walk(j+1,p,c);walk(j+1,add(p,s.w[j]),c+1);walk(j+1,add(p,mul(s.w[j],[0n,1n])),c+1)}
    walk(0,[0n,0n],0);
    // For odd b the odd class is larger; for even b the even class is larger.
    // Drop its last point, preserving origin and the unit witness edges.
    if(A.length>B.length)A.pop();else B.pop();
    const res=metrics(A,B,s.P,0);
    return {family:"triangle",b,high,T:s.T.toString(),primes:s.primes.map(String),...res};
  }
  function switches(b){
    const z=Array.from({length:b},(_,j)=>[BigInt(j+1),BigInt((j+1)**2+1)]);
    const S=z.map((v,j)=>prod(z.filter((_,k)=>k!==j).map(x=>sub(v,x))));
    const D=8n*S.reduce((a,x)=>a*norm(x),1n);
    const roots=Array.from({length:b-1},(_,j)=>[BigInt(b+2+j),BigInt(j+3)]);
    let words=[],Bmax=3n;
    for(let mask=0;mask<2**(b-1);mask++){
      const d=z.map((v,j)=>{
        const f=prod(roots.map((r,k)=>sub(v,(mask>>k)&1?conj(r):r)));
        const v2=scale(mul(f,conj(S[j])),D/norm(S[j]));
        assert(v2[0]%8n===0n&&v2[1]%8n===0n&&norm(v2)>0n,"clear denominator");
        Bmax=Bmax>l1(v2)?Bmax:l1(v2);return v2;
      });words.push(d);
    }
    const s=setup(b,4n*Bmax,true);
    const V=words.map(d=>sum(d.map((x,j)=>mul(x,s.w[j]))));
    const L=norm(V[0]);assert(V.every(x=>norm(x)===L),"switch equality");
    const t=scale(s.w[0],3n),B=[...V,...s.w,t],A=B.map(x=>sub(t,x));
    const res=metrics(A,B,s.P,V.length);
    assert(res.K>=V.length/2&&res.max_pin_A>=V.length,"circle capacity");
    return {family:"switch",b,high:true,T:s.T.toString(),primes:s.primes.map(String),...res};
  }
  let results=[];
  for(let b=2;b<=7;b++){results.push(tri(b,false));results.push(tri(b,true))}
  for(let b=3;b<=9;b++)results.push(switches(b));
  return results;
}
console.log(JSON.stringify(experiment()));
