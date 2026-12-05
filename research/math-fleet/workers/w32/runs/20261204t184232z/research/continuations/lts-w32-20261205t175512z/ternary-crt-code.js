function experiment(){
 const mod=(a,p)=>(a%p+p)%p, add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, conj=([a,b])=>[a,-b];
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a}, inv=(a,p)=>{for(let i=1n;i<p;i++)if(mod(a*i,p)===1n)return i;throw Error("inverse")}, round=(a,b)=>a>=0n?(a+b/2n)/b:-((-a+b/2n)/b);
 const factor=p=>{for(let a=1n;a*a<p;a++)for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p)return [a,b];throw Error("not split")};
 const cmp=(a,b)=>norm(a)<norm(b)?-1:norm(a)>norm(b)?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:a[1]>b[1]?1:0;
 const block=t=>[[0,0,0],...Array.from({length:3},(_,i)=>Array.from({length:t-1},(_,j)=>Array.from({length:3},(_,k)=>k===i?j+1:0))).flat()];
 const inc=(m,k,v=1)=>m.set(k,(m.get(k)||0)+v), max=m=>Math.max(0,...m.values());
 let out=[];
 for(const raw of [[5,13,17,29,37,41],[5,13,17,101,109,113],[5,13,17,1009,1013,1021]]){
  const ps=raw.map(BigInt), gs=ps.map(factor), G=gs.reduce(mul,[1n,0n]), P=norm(G), rs=gs.map(([a,b],i)=>mod(-a*inv(b,ps[i]),ps[i]));
  for(const t of [2,3]){
   const C=block(t).flatMap(a=>block(t).map(b=>a.concat(b)));
   const tagDiffs=new Map();for(const a of C)for(const b of C)inc(tagDiffs,a.map((v,i)=>v-b[i]).join(","));
   const E=[...tagDiffs.values()].reduce((s,x)=>s+x*x,0);
   function nearest(tag,q){
    // Integer CRT for x, then Gaussian nearest representative.
    const x=mod(tag.reduce((s,v,i)=>{const Q=P/ps[i];return s+BigInt(v)*Q*inv(Q%ps[i],ps[i])},0n),P);
    let z=[x,0n], w=mul(z,conj(G));z=sub(z,mul(G,w.map(a=>round(a,P))));
    // Independently solve successive Gaussian CRT conditions.
    let z2=[0n,0n], g=[1n,0n];
    for(let i=0;i<6;i++){
     const L=([a,b])=>mod(a+rs[i]*b,ps[i]);const h=L(g)?g:mul(g,[0n,1n]);
     z2=add(z2,mul(h,[mod((BigInt(tag[i])-L(z2))*inv(L(h),ps[i]),ps[i]),0n]));g=mul(g,gs[i]);
    }
    if(g.some((v,i)=>v!==G[i]))throw Error("G");
    let w2=mul(z2,conj(G));z2=sub(z2,mul(G,w2.map(a=>round(a,P))));
    function pool(a){let u=[];for(let i=-4n;i<=4n;i++)for(let j=-4n;j<=4n;j++)u.push(add(a,mul(G,[i,j])));return u.sort(cmp).slice(0,2*q)}
    let u=pool(z),v=pool(z2);
    if(u.some((a,i)=>String(a)!==String(v[i])))throw Error("CRT mismatch");
    for(const a of u)if(ps.some((p,i)=>mod(a[0]+rs[i]*a[1],p)!==BigInt(tag[i])))throw Error("bad tag");
    return u;
   }
   for(const q of [1,2,4]){
    const A=[],B=[];for(const tag of C){let pts=nearest(tag,q);for(let i=0;i<q;i++){A.push({z:pts[2*i],tag});B.push({z:pts[2*i+1],tag});}}
    const n=A.length;if(new Set([...A,...B].map(a=>String(a.z))).size!==2*n)throw Error("overlap");
    const h=new Map(),vmap=new Map(),synd=new Map(),fiber=new Map();let X=0n,dg=0n,minD=P;
    for(const a of A)for(const b of B){
     const v=sub(a.z,b.z),d=norm(v),delta=a.tag.map((x,i)=>x-b.tag[i]),key=String(delta),vk=String(v),D=ps.reduce((z,p,i)=>delta[i]===0?z*p:z,1n);
     if(!delta.slice(0,3).includes(0)||!delta.slice(3).includes(0)||d===0n||d%D!==0n)throw Error("divisor");
     if(ps.some((p,i)=>mod(v[0]+rs[i]*v[1],p)!==mod(BigInt(delta[i]),p)))throw Error("syndrome");
     X=d>X?d:X;dg=gcd(dg,d);minD=D<minD?D:minD;
     inc(h,d);inc(vmap,vk);inc(synd,key);
     const fk=key+";"+String(d);if(!fiber.has(fk))fiber.set(fk,{D,d,vs:new Set(),first:v});
     const f=fiber.get(fk);if(norm(sub(v,f.first))%(P*(P/D))!==0n)throw Error("stronger CRT collision");
     f.vs.add(vk);
    }
    // Independent vector-aggregation count, and independent norm identity on every pair.
    let v2=new Map(),h2=new Map();for(const b of B)for(const a of A){let v=[a.z[0]-b.z[0],a.z[1]-b.z[1]];inc(v2,String(v));let d=norm(a.z)+norm(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);inc(h2,d)}
    if(h.size!==h2.size||[...h].some(([d,m])=>h2.get(d)!==m)||vmap.size!==v2.size||[...vmap].some(([v,m])=>v2.get(v)!==m))throw Error("hist mismatch");
    const ev=[...vmap.values()].reduce((s,x)=>s+x*x,0),ed=[...h.values()].reduce((s,x)=>s+x*x,0);
    if(ev>q**3*E)throw Error("energy violation");
    let forcedPairs=0,ambiguous=0,largest=0,forcedFibers=0,nonSingleton=0;for(const f of fiber.values()){
     const size=f.vs.size;largest=Math.max(largest,size);if(size>1)nonSingleton++;
     if(P*(P/f.D)>4n*X){forcedFibers++;forcedPairs+=size;if(size!==1)throw Error("forced injectivity")}else ambiguous++;
    }
    // Compare with exact ordinary disjoint parity grid of equal cardinalities.
    const aa=[],bb=[];let L=Math.ceil(Math.sqrt(2*n))+1;for(let i=0;i<L;i++)for(let j=0;j<L;j++)((i+j)%2?bb:aa).push([i,j]);
    let grid=new Set();for(const a of aa.slice(0,n))for(const b of bb.slice(0,n))grid.add((a[0]-b[0])**2+(a[1]-b[1])**2);
    out.push({primes:raw,alphabet:t,tags:C.length,q,n,pairs:n*n,K:h.size,gridK:grid.size,gcd:String(dg),X:String(X),P:String(P),minDivisor:String(minD),tagEnergy:E,vectorEnergy:ev,tagEnergyBound:q**3*E,scalarEnergy:ed,vectorCount:vmap.size,syndromeNormFibers:fiber.size,forcedFibers,nonSingletonFibers:nonSingleton,maxVectorsPerSyndromeNorm:largest,unforcedFibers:ambiguous,vectorHistMax:[...vmap.values()].reduce((a,b)=>Math.max(a,b),0),scalarHistMax:[...h.values()].reduce((a,b)=>Math.max(a,b),0)});
   }
  }
 }
 return out;
}
console.log(JSON.stringify(experiment(),null,2));
