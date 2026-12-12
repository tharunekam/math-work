function replayTernary(input) {
 const nrm=([x,y])=>x*x+y*y, prod=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1]], hprod=xs=>xs.reduce(prod,[1n,0n]), inv=([x,y])=>[x,-y],gcd=(a,b)=>{while(b!==0n){let q=a%b;a=b;b=q}return a<0n?-a:a};
 const divides=([x,y],[a,b])=>{const p=a*a+b*b;return (x*a+y*b)%p===0n&&(y*a-x*b)%p===0n};
 const sign=(a,s)=>a.map(v=>s*v),rot=([x,y])=>[-y,x],minus=([x,y],[a,b])=>[x-a,y-b],det=([x,y],[a,b])=>x*b-y*a;
 let fields=0,edges=0,supportChecks=0,retagChecks=0,secantIdealChecks=0,detChecks=0,singletonChecks=0,dirtyTriangleChecks=0,radialFields=0,primeChecks=0,cleanQuotaChecks=0;
 const seenPrimes=new Set();
 for(const data of input.cases){
  const zs=data.factors.map(z=>z.map(BigInt)),ps=zs.map(nrm),Q=ps.reduce((a,b)=>a*b,1n),h=ps.length,k=data.k;
  if(Q!==BigInt(data.Q)||ps.map(String).join()!=data.primes.join())throw Error("prime product");
  for(const p of ps){if(seenPrimes.has(p))continue;seenPrimes.add(p);if(p<5n||p%4n!==1n)throw Error("split prime");for(let i=3n;i*i<=p;i+=2n)if(p%i===0n)throw Error("not prime");primeChecks++}
  function words(i,w,s,out){if(s>k)return;if(i===h){out.push(w);return}for(let t=0;t<3;t++)words(i+1,w.concat(t),s+(t===2?1:0),out)}
  const W=[];words(0,[],0,W);
  for(const want of data.configs){
   const mode=want.mode;
   const points=[],dirtyProducts=[],wordsAt=[];
   for(const w of W){
    const factors=w.map((t,j)=>{let z=zs[j];if(t===1)return inv(z);if(t===0)return z;
      if(mode===0)return [ps[j],0n];
      if(mode===2&&(w.reduce((a,b)=>a+b,0)+j)%2===1)z=inv(z);
      return prod(z,z);
    });
    const point=hprod(factors),r=w.reduce((s,t,j)=>t===2?s*ps[j]:s,1n);
    if(nrm(point)!==Q*r)throw Error("radius reconstruction");radialFields++;
    for(const s of [1n,-1n]){points.push(sign(point,s));dirtyProducts.push(r);wordsAt.push(w)}
   }
   const n=points.length,S=new Set(points.map(String));if(S.size!==n||points.some(a=>S.has(String(rot(a)))))throw Error("set");
   const actualOrientations=points.map((point,i)=>zs.map((z,j)=>{
     const plus=divides(point,z),minus=divides(point,inv(z));if(!plus&&!minus)throw Error("not covered");
     if(mode===0&&(plus&&minus?2:plus?0:1)!==wordsAt[i][j])throw Error("local orientation");
     return plus&&minus?2:plus?0:1;
   }));
   let G=0n,R2=0n,all=new Set(),maxFiber=0,firstK=0,cleanMinK=n,dirtyMinK=n,crossRadPairs=0,maxRadLayers=0,localDet=0,localCrossDet=0,localSing=0,localStrong=0,cleanPins=0,localSupport=0;
   const norms=points.map(nrm);
   for(const v of norms)if(v>R2)R2=v;
   for(let i=0;i<n;i++){
    const a=points[i],A=norms[i],u=actualOrientations[i],r=dirtyProducts[i],P=Q/r;
    const buckets=new Map();
    for(let j=0;j<n;j++){
     const c=points[j],d=A+norms[j]+2n*det(a,c);
     if(d<=0n)throw Error("nonpositive distance");
     all.add(d);G=gcd(G,d);edges++;
     if(mode===0)for(let l=0;l<h;l++){const v=actualOrientations[j][l],actualOpp=u[l]!==2&&v!==2&&u[l]!==v;if(actualOpp!==(d%ps[l]!==0n))throw Error("actual Gaussian support");localSupport++}
     if(!buckets.has(d))buckets.set(d,[]);buckets.get(d).push(j);
    }
    if(i===0)firstK=buckets.size;
    if(r===1n)cleanMinK=Math.min(cleanMinK,buckets.size);else dirtyMinK=Math.min(dirtyMinK,buckets.size);
    let strong=0;
    for(const [d,js] of buckets){
     const m=js.length,byRad=new Map();
     for(const j of js){const R=norms[j];byRad.set(R,(byRad.get(R)||0)+1)}
     maxFiber=Math.max(maxFiber,m);maxRadLayers=Math.max(maxRadLayers,byRad.size);
     crossRadPairs+=m*(m-1)/2-[...byRad.values()].reduce((a,b)=>a+b*(b-1)/2,0);
     if(mode!==0)continue;
     const selected=[],secants=[];let D=1n;
     for(let l=0;l<h;l++)if(u[l]!==2){const pin=u[l]===0?zs[l]:inv(zs[l]);if(d%ps[l]===0n){selected.push(pin);secants.push(pin)}else{selected.push(inv(pin));secants.push([ps[l],0n]);D*=ps[l]}}
     const beta=hprod(selected),lambda=hprod(secants);
     if(nrm(beta)!==P||nrm(lambda)!==P*D)throw Error("ideal norm");
     for(const j of js){
      if(!divides(rot(points[j]),beta))throw Error("retag");retagChecks++;
      const diff=minus(rot(points[j]),rot(points[js[0]]));
      if(!divides(diff,lambda))throw Error("secant ideal");secantIdealChecks++;
      const B=norms[j],gap=P*D-4n*(A+B);
      if(gap>0n&&gap*gap>64n*A*B){localSing++;if(m!==1)throw Error("actual local singleton")}
      if(r===1n&&D*Q>16n*B){strong++;if(m!==1)throw Error("strong singleton")}
     }
     for(let x=0;x<m;x++)for(let y=x+1;y<m;y++)for(let z=y+1;z<m;z++){
      const b=points[js[x]],c=points[js[y]],e=points[js[z]],triangle=det(b,c)+det(c,e)+det(e,b);
      if(triangle===0n||triangle%(P*D*D)!==0n)throw Error("shoelace divisor");
      localDet++;if(norms[js[x]]!==norms[js[y]]||norms[js[y]]!==norms[js[z]])localCrossDet++;
     }
    }
    if(mode===0&&r===1n){cleanPins++;localStrong+=strong;if(ps.some(p=>p>16n)){if(6*strong<n)throw Error("quota");cleanQuotaChecks++}}
   }
   const got={mode,n,K:all.size,gcd:String(G),R2:String(R2),subperiod:R2<Q*Q,maxFiber,firstK,cleanMinK,dirtyMinK,crossRadPairs,maxRadLayers,detChecks:localDet,crossDirtyTriangles:localCrossDet,singletonChecks:localSing,cleanStrongSingletons:localStrong,cleanPins,supportChecks:localSupport,edges:n*n};
   for(const [key,val] of Object.entries(got)){if(want[key]!==val)throw Error("replay mismatch "+key+" "+val+" "+want[key]);fields++}
   supportChecks+=localSupport;detChecks+=localDet;dirtyTriangleChecks+=localCrossDet;singletonChecks+=localSing;
  }
 }
 return {configurations:input.summary.configs,fields,edges,supportChecks,retagChecks,secantIdealChecks,detChecks,dirtyTriangleChecks,singletonChecks,radialFields,primeChecks,cleanQuotaChecks};
}
console.log(JSON.stringify(replayTernary(require('./ternary-circles.json')),null,2));
