function runTernary() {
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b,conj=([a,b])=>[a,-b],neg=([a,b])=>[-a,-b],rot=([a,b])=>[-b,a],gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const prime=p=>{for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return p>1n};
 const pools=[[[1,2],[3,2],[1,4],[5,2],[5,4]],[[3,2],[1,4],[5,2],[1,6],[5,4]],[[1,2],[3,2],[5,8],[7,10],[15,4]],[[1,2],[9,4],[15,28],[3,100],[215,232]]];
 const summary={cases:0,configs:0,edges:0,supportChecks:0,triangleChecks:0,crossDirtyTriangles:0,singletonChecks:0,cleanStrongSingletons:0,cleanPins:0,allConstructedBetter:true,allPrimitive:true,allSubperiod:true};
 const cases=[];
 for(const pool of pools)for(let h=2;h<=pool.length;h++)for(let k=1;k<=Math.min(2,h-1);k++){
  const z=pool.slice(0,h).map(w=>w.map(BigInt)),ps=z.map(norm),Q=ps.reduce((a,b)=>a*b,1n);
  if(ps.some(p=>!prime(p))||new Set(ps.map(String)).size!==h)throw Error("prime pool");
  const words=[];for(let a=0;a<3**h;a++){let v=a,w=[];for(let i=0;i<h;i++){w.push(v%3);v=Math.floor(v/3)}if(w.filter(x=>x===2).length<=k)words.push(w)}
  const configs=[];
  for(let mode=0;mode<3;mode++){
   const A=[],tags=[],rad=[];
   for(const w of words){let v=[1n,0n],r=1n;for(let i=0;i<h;i++){let f=z[i];if(w[i]===1)f=conj(f);if(w[i]===2){r*=ps[i];if(mode===0)f=[ps[i],0n];else {if(mode===2&&(w.reduce((s,x)=>s+x,0)+i)%2!==0)f=conj(f);f=mul(f,f)}}v=mul(v,f)}
    if(norm(v)!==Q*r)throw Error("radial product");
    A.push(v,neg(v));tags.push(w,w);rad.push(r,r);
   }
   const B=A.map(rot),n=A.length,as=new Set(A.map(String));
   if(as.size!==n||B.some(b=>as.has(String(b))))throw Error("disjointness");
   const pal=new Set();let g=0n,maxFiber=0,firstK=0,crossRadPairs=0,maxRadLayers=0,detChecks=0,crossDirtyTriangles=0,singletonChecks=0,cleanStrongSingletons=0,cleanPins=0,supportChecks=0,cleanMinK=n,dirtyMinK=n;
   for(let i=0;i<n;i++){
    const a=A[i],u=tags[i],r=rad[i],P=Q/r;const fibres=new Map();
    for(let j=0;j<n;j++){
     const b=B[j],v=tags[j],dx=a[0]-b[0],dy=a[1]-b[1],d=dx*dx+dy*dy;pal.add(d);g=gcd(g,d);
     let D=1n;if(mode===0)for(let q=0;q<h;q++){const mism=u[q]!==2&&v[q]!==2&&u[q]!==v[q];if((d%ps[q]!==0n)!==mism)throw Error("actual support");if(mism)D*=ps[q];supportChecks++}
     const f=fibres.get(d)||{ids:[],D};if(mode===0&&f.D!==D)throw Error("label support");f.ids.push(j);fibres.set(d,f);
    }
    if(i===0)firstK=fibres.size;
    if(r===1n)cleanMinK=Math.min(cleanMinK,fibres.size);else dirtyMinK=Math.min(dirtyMinK,fibres.size);
    let strong=0;
    for(const f of fibres.values()){
     const ids=f.ids,m=ids.length,D=f.D;maxFiber=Math.max(maxFiber,m);maxRadLayers=Math.max(maxRadLayers,new Set(ids.map(j=>String(rad[j]))).size);
     for(let l=0;l<m;l++)for(let t=l+1;t<m;t++)if(rad[ids[l]]!==rad[ids[t]])crossRadPairs++;
     if(mode===0){
      for(const j of ids){
       const na=r*r,nb=r*rad[j],E=D-4n*(na+nb);
       if(E>0n&&E*E>64n*na*nb){singletonChecks++;if(m!==1)throw Error("local singleton");}
       if(r===1n&&D>16n*rad[j]){strong++;if(m!==1)throw Error("strong singleton");}
      }
      for(let l=0;l<m;l++)for(let t=l+1;t<m;t++)for(let v=t+1;v<m;v++){
       const b=B[ids[l]],c=B[ids[t]],d=B[ids[v]],det=(c[0]-b[0])*(d[1]-b[1])-(c[1]-b[1])*(d[0]-b[0]);
       if(det===0n||det%(P*D*D)!==0n)throw Error("cross-tag determinant");
       detChecks++;if(new Set([rad[ids[l]],rad[ids[t]],rad[ids[v]]].map(String)).size>1)crossDirtyTriangles++;
      }
     }
    }
    if(mode===0&&r===1n){cleanPins++;cleanStrongSingletons+=strong;if(ps.some(p=>p>16n)&&6*strong<n)throw Error("ternary truncation bound");}
   }
   const R2=rad.reduce((a,b)=>a>b?a:b,1n)*Q;
   const c={mode,n,K:pal.size,gcd:String(g),R2:String(R2),subperiod:R2<Q*Q,maxFiber,firstK,cleanMinK,dirtyMinK,crossRadPairs,maxRadLayers,detChecks,crossDirtyTriangles,singletonChecks,cleanStrongSingletons,cleanPins,supportChecks,edges:n*n};configs.push(c);
   summary.configs++;summary.edges+=c.edges;summary.supportChecks+=supportChecks;summary.triangleChecks+=detChecks;summary.crossDirtyTriangles+=crossDirtyTriangles;summary.singletonChecks+=singletonChecks;summary.cleanStrongSingletons+=cleanStrongSingletons;summary.cleanPins+=cleanPins;summary.allPrimitive&&=g===2n;summary.allSubperiod&&=c.subperiod;
  }
  if(configs.some(c=>c.n!==configs[0].n||c.R2!==configs[0].R2))throw Error("unmatched");
  summary.allConstructedBetter&&=configs[0].K<Math.min(configs[1].K,configs[2].K);
  cases.push({primes:ps.map(String),factors:z.map(w=>w.map(String)),k,Q:String(Q),configs});
  summary.cases++;
 }
 return {summary,cases};
}
console.log(JSON.stringify(runTernary(),null,2));
