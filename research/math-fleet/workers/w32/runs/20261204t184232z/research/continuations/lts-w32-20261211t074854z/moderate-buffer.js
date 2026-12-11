function runExperiment(T,cases){
  const abs=x=>x<0n?-x:x, mod=(x,p)=>((x%p)+p)%p;
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
  const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],scale=([a,b],c)=>[a*c,b*c],norm=([a,b])=>a*a+b*b;
  const inverse=(a,p)=>{let [x,y,u,v]=[mod(a,p),p,1n,0n];while(y){let q=x/y;[x,y,u,v]=[y,x-q*y,v,u-q*v]}if(x!==1n)throw Error("nonunit");return mod(u,p)};
  const ev=([a,b],t,p)=>mod(a+b*t,p), key=z=>z.join(",");
  const nearest=(a,n)=>a>=0n?(a+n/2n)/n:-((-a+n/2n)/n);
  const reduce=(z,v)=>{const w=mul(z,conj(v)),n=norm(v);return sub(z,mul(v,w.map(a=>nearest(a,n))))};
  const base=[[2n,1n],[3n,2n],[4n,1n],[5n,2n],[6n,1n],[5n,4n]];

  const results=[];
  for(const [b,L] of cases){
    const factors=[...base.slice(0,2*b),T], primes=factors.map(norm), Q=primes.reduce((a,b)=>a*b,1n), m=2**factors.length, n=m*L*L;
    const A=[],B=[],seenB=new Set(), groups=[];
    let trials=0;
    for(let h=0;h<m;h++){
      const type=(h>>(2*b))&1;
      const chosen=factors.map((z,j)=>((h>>j)&1)?conj(z):z);
      const inside=chosen.map((_,j)=>j>=type*b&&j<(type+1)*b);
      let U=[1n,0n],W=[1n,0n],q=1n,D=1n;
      for(let j=0;j<chosen.length;j++)if(inside[j]){U=mul(U,chosen[j]);q*=primes[j]}else{W=mul(W,mul(chosen[j],chosen[j]));if(j<2*b)D*=primes[j]}
      const V=mul(U,W),N=[q*q-2n,3n*q];
      const roots=chosen.map(([a,c],j)=>mod(-a*inverse(c,primes[j]),primes[j]));
      let crt=0n;
      for(let j=0;j<chosen.length;j++)if(inside[j]){
        const p=primes[j],t=roots[j],rhs=mod(-D*ev(N,t,p)*inverse(ev(conj(U),t,p),p),p),M=q/p;
        crt=mod(crt+rhs*M*inverse(M,p),q);
      }
      const w=reduce([crt,0n],U);
      let found=false;
      for(let ell=0;ell<10000&&!found;ell++){
        trials++;
        const w0=add(w,scale(U,BigInt(ell))),z0=mul(W,w0),a0=add(scale(z0,q),scale(mul(V,N),D)),b0=scale(z0,q);
        const aa=[],bb=[];
        for(let j=0;j<L;j++)for(let k=0;k<L;k++){
          const step=scale(mul(V,[2n*q*BigInt(j),2n*BigInt(k)]),q*D);
          aa.push(add(a0,step));bb.push(add(b0,step));
        }
        let ok=true;
        for(let j=0;j<chosen.length&&ok;j++){
          const p=primes[j],t=roots[j];
          if(aa.some(a=>ev(a,t,p)!==0n||ev(a,-t,p)===0n))ok=false;
          if(!inside[j]&&bb.some(z=>ev(z,t,p)!==0n||ev(z,-t,p)===0n))ok=false;
        }
        if(!ok||bb.some(z=>seenB.has(key(z))))continue;
        found=true; for(const z of bb)seenB.add(key(z));
        A.push(...aa.map(z=>({z,h,type})));B.push(...bb.map(z=>({z,h,type})));
        groups.push({h,type,q:q.toString(),D:D.toString(),ell,a0:a0.map(String),b0:b0.map(String),V:V.map(String)});
      }
      if(!found)throw Error("lift exhausted");
    }
    if(new Set(A.map(a=>key(a.z))).size!==n||seenB.size!==n||A.some(a=>seenB.has(key(a.z))))throw Error("not disjoint");
    let maxRadius2=0n;for(const {z} of [...A,...B])if(norm(z)>maxRadius2)maxRadius2=norm(z);
    let g=0n, checks=0, quad=0, minPinned=n,maxMultiplicity=0, minOpp=n, oppCollisionPins=0;
    const all=new Set(), local=[new Set(),new Set()];
    for(let i=0;i<n;i++){
      const a=A[i],counts=new Map(),opp=new Set();
      for(let j=0;j<n;j++){
        const bb=B[j],d=norm(sub(a.z,bb.z));
        if(g!==1n)g=gcd(g,d);
        all.add(d);counts.set(d,(counts.get(d)||0)+1);if(a.type!==bb.type)opp.add(d);
        if(a.h===bb.h)local[a.type].add(d);
        for(let p=0;p<primes.length;p++){
          const inside=p>=bb.type*b&&p<(bb.type+1)*b;
          const expected=inside||((a.h>>p)&1)===((bb.h>>p)&1);
          if((d%primes[p]===0n)!==expected)throw Error("support mismatch");
          checks++;
        }
      }
      minPinned=Math.min(minPinned,counts.size);minOpp=Math.min(minOpp,opp.size);if(opp.size<n/2)oppCollisionPins++;
      for(const c of counts.values())maxMultiplicity=Math.max(maxMultiplicity,c);
      const j=Math.floor((i%(L*L))/L), k=i%L;
      if(j<L-1&&k<L-3){
        const off=a.h*L*L;
        const ds=[[j,k],[j,k+3],[j+1,k+1],[j+1,k+2]].map(([u,v])=>norm(sub(a.z,B[off+u*L+v].z)));
        if(!ds.every(d=>d===ds[0]))throw Error("quad witness");
        quad++;
      }
    }
    results.push({b,L,n,Q:String(Q),primes:primes.map(String),rawGcd:String(g),maxRadius2:String(maxRadius2),subperiod:maxRadius2<Q**4n,rawRadiusRatio:Math.sqrt(Number(maxRadius2))/Number(Q*Q),palette:all.size,localPalettes:local.map(s=>s.size),minPinned,maxMultiplicity,quad,checks,trials,minOpp,oppCollisionPins,bufferInjectivityThreshold:4n*maxRadius2<norm(T)**4n,groups});
  }
  return results;
}
const seeds=[[5n,6n],[1n,10n],[7n,10n],[1n,16n],[15n,28n],[3n,100n],[215n,232n]];
const results=[];
for(const T of seeds)for(const [B,L] of [[1,4],[1,6],[2,4]]){
 try{const [x]=runExperiment(T,[[B,L]]);results.push(x)}catch(e){results.push({T:T.map(String),b:B,L,error:String(e)})}
}
console.log(JSON.stringify(results,null,2));
