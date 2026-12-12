const experiment = function experiment(){
  const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b]}return a};
  const check=(b)=>{if(!b)throw Error("assertion failed")};
  const add=(m,k,v=1)=>m.set(k,(m.get(k)||0)+v);
  const choose2=n=>n*(n-1)/2;
  const norm=(x,y)=>{let z=x*x+y*y;check(Number.isSafeInteger(z));return z};
  function tags(G,d){
    const ps=G.flat(),T=ps.reduce((x,y)=>x*y,1), A=[],B=[];
    for(let t=0;t<(1<<G.length);t++)for(let side=0;side<2;side++){
      let r=0;
      for(let j=0;j<ps.length;j++){
        const p=ps[j],w=T/p;let inv=1;while((w*inv)%p!==1)inv++;
        const bit=((t>>(j>>1))&1)^(side&&(j%2));
        r+=d*bit*w*inv;
      }(side?B:A).push(r%T)
    }check(new Set(A.concat(B)).size===A.length+B.length);
    return [T,A,B];
  }
  function pin(R,a,b,k,ax,ay){
    let h=null,h2=Infinity;const H=Math.floor(Math.sqrt(2*R));
    for(let u=-H;u<=H;u++)for(let v=-H;v<=H;v++){
      let q=u*u+v*v;if(q&&q<h2&&(a*u+b*v)%R===0){h=[u,v];h2=q}
    }check(h2<=2*R);
    let F=new Map(),J=new Map();
    for(let x=-ax;x<k-ax;x++)for(let y=-ay;y<k-ay;y++){
      let N=norm(a+R*x,b+R*y);if(!F.has(N))F.set(N,[]);F.get(N).push([x,y]);add(J,`${N},${h[0]*y-h[1]*x}`);
    }
    let pairs=0,nonparallel=0,maxFiber=0;
    for(const f of F.values()){
      maxFiber=Math.max(maxFiber,f.length);
      for(let i=0;i<f.length;i++)for(let j=0;j<i;j++){
        let dx=f[i][0]-f[j][0],dy=f[i][1]-f[j][1],g=gcd(dx,dy);
        check((a*(dx/g)+b*(dy/g))%R===0);
        pairs++;nonparallel+=Number(h[0]*dy!==h[1]*dx)
      }
    }
    let par=0;for(const n of J.values()){check(n<=2);par+=choose2(n)}
    check(nonparallel===pairs-par);
    check(nonparallel<=128*(k-1)**2*(Math.floor(Math.log2(k-1))+1)/R);
    return {K:F.size,maxFiber,pairs,nonparallel,shortest:h}
  }
  function full(G,k,d,s=0){
    const [T,A,B]=tags(G,d),n=A.length*k*k,F=new Map();
    check(gcd(1+s*s,T)===1);
    let common=0,edges=0,maxPinFiber=0,nonparallel=0;
    // Enumerate all physical displacement vectors. Weight by the product of 1D overlap counts.
    for(const a of A)for(const b of B){
      let x0=b-a,y0=(s*b)%T-(s*a)%T,D=gcd(x0,T),R=T/D;
      check(y0%D===0);
      for(let x=1-k;x<k;x++)for(let y=1-k;y<k;y++){
        let N=norm(x0+T*x,y0+T*y);check(gcd(N,T)===D&&N%(D*D)===0);
        let w=(k-Math.abs(x))*(k-Math.abs(y));add(F,N,w);edges+=w;common=gcd(common,N);
      }
      const z=pin(R,x0/D,y0/D,k,Math.floor(k/2),Math.floor(k/2));maxPinFiber=Math.max(maxPinFiber,z.maxFiber);nonparallel+=z.nonparallel;
    }
    check(edges===n*n);let maxEdgeFiber=0;for(const m of F.values())maxEdgeFiber=Math.max(maxEdgeFiber,m);
    return {G,k,d,s,n,K:F.size,edges,common,maxEdgeFiber,maxPinFiber,nonparallel}
  }
  function sparse(G,k,q,d,mode){
    const [T,A,B]=tags(G,d);
    function points(rs,side){let out=[];for(let t=0;t<rs.length;t++){
      let base=[];for(let x=0;x<k;x++)for(let y=0;y<k;y++)base.push([x,y]);
      let f;
      if(mode==="stride")f=Array.from({length:q},(_,i)=>base[Math.floor(i*base.length/q)]);
      else {const score=([x,y])=>mode==="disk"?(2*x-k+1)**2+(2*y-k+1)**2:(x+y+t+side)%5;
        f=base.sort((a,b)=>score(a)-score(b)||a[0]-b[0]||a[1]-b[1]).slice(0,q)}
      for(const [x,y] of f)out.push([rs[t]+T*x,T*y,rs[t]]);
    }return out}
    const P=points(A,0),Q=points(B,1),n=P.length,F=new Set();
    check(n===Q.length&&new Set(P.concat(Q).map(a=>a.slice(0,2).join(","))).size===2*n);
    let minPin=n,maxPinFiber=0,nonreflection=0,common=0;
    for(const a of P){
      let H=new Map(),J=new Map();
      for(const b of Q){
        let x=b[0]-a[0],y=b[1]-a[1],N=norm(x,y),D=gcd(b[2]-a[2],T);
        check(gcd(N,T)===D&&N%(D*D)===0);
        F.add(N);common=gcd(common,N);add(H,N);add(J,`${N},${x}`)
      }
      minPin=Math.min(minPin,H.size);for(const v of H.values()){maxPinFiber=Math.max(maxPinFiber,v);nonreflection+=choose2(v)}
      for(const v of J.values())nonreflection-=choose2(v)
    }
    return {G,k,q,d,mode,n,K:F.size,edges:n*n,common,minPin,maxPinFiber,nonreflection}
  }
  const fulls=[],spars=[],oblique=[],boxes=[];
  for(const [G,k] of [[[[5,13]],8],[[[5,13]],24],[[[5,13]],48],[[[5,13]],96],[[[5,17]],48],[[[13,17]],48],[[[5,13],[17,29]],16],[[[5,13],[101,109]],12]])for(const d of [1,2])fulls.push(full(G,k,d));
  for(const [G,k,q] of [[[[5,13]],24,128],[[[5,13]],48,128],[[[5,13],[17,29]],16,48],[[[5,13],[101,109]],12,48]])for(const d of [1,2])for(const m of ["disk","stride","residue"])spars.push(sparse(G,k,q,d,m));
  for(const [G,k] of [[[[5,13]],16],[[[5,13]],48],[[[13,17]],48],[[[5,13],[101,109]],12]])for(const s of [0,1,3])if(gcd(1+s*s,G.flat().reduce((x,y)=>x*y,1))===1)for(const d of [1,2])oblique.push(full(G,k,d,s));
  for(const R of [5,13,17,29,65])for(const c of [1,2])for(const k of [32,64,128,256])boxes.push({R,c,k,...pin(R,c,0,k,k/2,k/2)});
  return {full:fulls,sparse:spars,oblique,boxes};
};
console.log(JSON.stringify(experiment(),null,2));
