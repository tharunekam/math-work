function experiment() {
 const assert=(b,m)=>{if(!b)throw Error(m||"assert")};
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
 const mod=(a,p)=>(a%p+p)%p;
 const prod=a=>a.reduce((x,y)=>x*y,1n);
 const prime=n=>{if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true};
 const cart=(L,g)=>{let v=[[]];for(let j=0;j<g;j++)v=v.flatMap(x=>L.map(y=>[...x,y]));return v};
 const stride=(L,n)=>Array.from({length:n},(_,i)=>L[Math.floor(i*L.length/n)]);
 const specs=[
 {groups:[[13,17]],g:2,k:5,w:[2,1],quota:24,seeds:[29,1009,1000001]},
 {groups:[[13,17]],g:3,k:5,w:[2,1],quota:80,seeds:[29,1009,1000001]},
 {groups:[[13,17]],g:2,k:8,w:[2,1],quota:100,seeds:[29,10009,1000001]},
 {groups:[[5,13],[17,29]],g:2,k:4,w:[1,1],quota:48,seeds:[37,1000033,100000001]},
 {groups:[[13,17],[29,37]],g:2,k:5,w:[2,1],quota:24,seeds:[41,1000033,100000001]}
 ];
 let records=[];
 for(const spec of specs){
  const {groups,g,k,w,quota}=spec, ps=groups.flat().map(BigInt),T=prod(ps),h=groups.length,M=2**h;
  let tags=[[],[]];
  for(let t=0;t<M;t++)for(let color=0;color<2;color++){
   let bits=groups.flatMap((_,i)=>{let b=(t>>i)&1;return color?[b,1-b]:[b,b]});
   // small CRT by explicit inverse search, not a floating-point coordinate computation.
   let r=0n;for(let j=0;j<ps.length;j++){let p=ps[j],a=T/p,v=1n;while(a*v%p!==1n)v++;r+=BigInt(bits[j])*a*v}r%=T;
   tags[color].push({bits,r});
  }
  const grid=[];for(let x=0;x<k;x++)for(let y=0;y<k;y++)grid.push([x,y]);
  const full=cart(grid,g),normw=BigInt(w[0]**2+w[1]**2);
  let BW=tags[1].map(t=>{let D=prod(ps.filter((p,j)=>!t.bits[j])),R=T/D,c=t.r/D;let L=grid.filter(([x,y])=>{let u=c+R*BigInt(x),v=R*BigInt(y);return mod(u*BigInt(w[0])+v*BigInt(w[1]),normw)===0n&&mod(v*BigInt(w[0])-u*BigInt(w[1]),normw)===0n});return cart(L,g)});
  let q=Math.min(quota,...BW.map(L=>L.length));assert(q>0,"empty mask");
  let A=tags[0].flatMap((t,j)=>stride(full,q).map(d=>({t:j,d,r:t.r,bits:t.bits})));
  for(const seed of spec.seeds){
   let P=[],p=seed;while(P.length<g){while(p%4!==1||!prime(p)||T%BigInt(p)===0n)p++;P.push(BigInt(p));p++}
   let Q=prod(P),W=P.map(p=>Q/p),S=W.reduce((a,b)=>a+b,0n);
   while(gcd(S,T)!==1n){P.pop();while(p%4!==1||!prime(p)||T%BigInt(p)===0n)p++;P.push(BigInt(p));p++;Q=prod(P);W=P.map(p=>Q/p);S=W.reduce((a,b)=>a+b,0n)}
   const coords=o=>{let x=o.r*S,y=0n;for(let i=0;i<g;i++){x+=T*W[i]*BigInt(o.d[i][0]);y+=T*W[i]*BigInt(o.d[i][1])}return [x,y]};
   let AA=A.map(o=>({...o,z:coords(o)}));
   for(const control of [false,true]){
    const B=tags[1].flatMap((t,j)=>stride(control?full:BW[j],q).map(d=>({t:j,d,r:t.r,bits:t.bits}))),BB=B.map(o=>({...o,z:coords(o)}));
    assert(new Set([...AA,...BB].map(o=>o.z.join(","))).size===2*AA.length,"disjoint");
    const pal=new Set(),pin=new Map();let spectrumGCD=0n,maxNorm=0n,checks=0,edges=0;
    for(const a of [...AA,...BB]){let v=a.z[0]**2n+a.z[1]**2n;if(v>maxNorm)maxNorm=v}
    for(let ai=0;ai<AA.length;ai++)for(const b of BB){
     const a=AA[ai],dx=b.z[0]-a.z[0],dy=b.z[1]-a.z[1],N=dx*dx+dy*dy;
     const N2=a.z[0]**2n+a.z[1]**2n+b.z[0]**2n+b.z[1]**2n-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);assert(N===N2&&N>0n,"distance");
     pal.add(N);spectrumGCD=gcd(spectrumGCD,N);edges++;
     for(let j=0;j<ps.length;j++){let match=a.bits[j]===b.bits[j];assert((N%ps[j]===0n)===match,"support");if(match)assert(N%(ps[j]**2n)===0n);checks++}
     if(ai===0){let key=b.t+":"+N; if(!pin.has(key))pin.set(key,{t:b.t,N,count:0});pin.get(key).count++}
    }
    let maxFiber=0,maxLocal=0,maxGlobal=0,strict=true,improved=0,globalSum=0,localSum=0;
    for(const {t,N,count} of pin.values()){
     const bt=tags[1][t],D=prod(ps.filter((p,j)=>!bt.bits[j])),R=T/D,c=bt.r/D,L=N/(D*D);
     assert(N%(D*D)===0n&&gcd(c,R)===1n);
     let H=[];
     for(let i=0;i<g;i++){
      let H_i=new Set();for(const [x,y] of grid){let X=c+R*BigInt(x),Y=R*BigInt(y);if(mod(W[i]**2n*(X*X+Y*Y)-L,P[i])===0n)H_i.add(x)}
      H.push([...H_i]);
      if(P[i]<=2n*R*R*BigInt(k*k))strict=false;
     }
     let local=H.reduce((a,b)=>a*b.length,1),global=0;
     function visit(i,x){if(i===g){if(mod((c*S+R*x)**2n-L,R*R)===0n)global++;return}for(const j of H[i])visit(i+1,x+W[i]*BigInt(j))}
     visit(0,0n);
     assert(count<=2*global&&global<=local&&global>0,"fiber theorem");
     if(global<local)improved++;
     if(strict&&R>=BigInt(k))assert(count<=2);
     maxFiber=Math.max(maxFiber,count);maxLocal=Math.max(maxLocal,local);maxGlobal=Math.max(maxGlobal,global);
     localSum+=local;globalSum+=global;
    }
    let forcedContent=0;for(const b of BB){let bt=tags[1][b.t],D=prod(ps.filter((p,j)=>!bt.bits[j])),R=T/D,c=bt.r/D;if(b.d.every(([x,y])=>{let u=c+R*BigInt(x),v=R*BigInt(y);return mod(u*BigInt(w[0])+v*BigInt(w[1]),normw)===0n&&mod(v*BigInt(w[0])-u*BigInt(w[1]),normw)===0n}))forcedContent++}
    if(!control)assert(forcedContent===BB.length);
    records.push({groups,g,k,w,quota:q,P:P.map(String),control,n:AA.length,K:pal.size,edges,checks,firstPin:pin.size,maxFiber,maxLocal,maxGlobal,improved,localSum,globalSum,strict,forcedContent,spectrumGCD:String(spectrumGCD),subperiod:maxNorm<Q*Q,subtenth:100n*maxNorm<Q*Q});
   }
  }
 }
 return records;
}
console.log(JSON.stringify(experiment(),null,2));
