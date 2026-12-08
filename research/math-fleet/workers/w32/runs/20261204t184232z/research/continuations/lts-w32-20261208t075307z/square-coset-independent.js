function replaySquareCosets(variable,coupled){
 const A=(v,m)=>{if(!v)throw Error(m)},N=z=>z[0]*z[0]+z[1]*z[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=z=>[z[0],-z[1]],mod=(x,p)=>(x%p+p)%p;
 const prod=a=>a.reduce((x,y)=>x*y,1n);
 function gcd(x,y){while(y)[x,y]=[y,x%y];return x<0n?-x:x}
 function pow(x,e,p){let v=1n;x=mod(x,p);while(e){if(e&1n)v=v*x%p;e>>=1n;x=x*x%p}return v}
 function round(x,q){let y=x/q,r=x%q;if(2n*r>q)y++;if(2n*r< -q)y--;return y}
 function reduce(z,L){const w=mul(z,conj(L)),q=N(L),t=mul(L,w.map(x=>round(x,q)));return z.map((x,i)=>x-t[i])}
 const out=[];
 for(const c of variable.configs){const w=c.best;if(!w)continue;const flat=c.primes.flat().map(x=>x.map(BigInt)),q=prod(flat.map(x=>x[0])),C=w.C.map(BigInt),pts=[...w.X,...w.Y].map(({S,z})=>({S,z:z.map(BigInt)})),n=w.n;
  let pointChecks=0,allPairs=0,valuationChecks=0,gapChecks=0,completePairs=0,G=0n,maxPin=0,fpMax=0;
  for(const a of pts){
   let D=[1n,0n];for(let j=0;j<flat.length;j++){const[p,x,y]=flat[j],sgn=a.S[j];if(sgn)D=mul(D,[x,BigInt(sgn)*y])}
   const nd=N(D),L=conj(D).map(x=>x*(q/nd)),s=reduce(mul(D,C),L),z=mul(L,s);
   A(z.every((x,i)=>x===a.z[i]),"independent D*C quotient construction");A(N(z)*BigInt(c.rhoD)**2n<=q*q,"height");
   for(let j=0;j<flat.length;j++){
    const[p,x,y]=flat[j],sgn=a.S[j],I=mod(-x*pow(y,p-2n,p),p);if(!sgn)A(a.z[0]%p===0n&&a.z[1]%p===0n,"full");else A(mod(a.z[0]+BigInt(sgn)*I*a.z[1],p)!==0n&&mod(a.z[0]-BigInt(sgn)*I*a.z[1],p)===0n,"strict omitted");
    pointChecks++;
   }
  }
  let palette=new Set(),patterns=new Set();const pins=Array.from({length:n},()=>({hist:new Map(),fp:new Map()}));
  for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++){
   const a=pts[i],b=pts[j],v=N(a.z)+N(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);A(v>0n,"distinct");let opp=1n,full=1n,pat=[];
   for(let k=0;k<flat.length;k++){
    const[p]=flat[k],x=a.S[k],y=b.S[k];const o=x*y===-1;pat.push(o?1:0);if(o)opp*=p;if(!x&&!y)full*=p;
    A(o?v%p!==0n:v%(p*p)===0n,"all pairs exact p valuation");valuationChecks++;
   }
   const normG=q*full/opp;A(opp>1n&&v%(normG*normG)===0n&&v>=normG*normG,"joint square ideal norm lower");A(2n*opp>BigInt(c.rhoD)*full,"coarse weighted conflict gap");gapChecks++;allPairs++;
   if(i<n&&j>=n){completePairs++;palette.add(v);G=gcd(G,v);const key=pat.join("");patterns.add(key);const {hist,fp}=pins[i];hist.set(v,(hist.get(v)||0)+1);fp.set(key,(fp.get(key)||0)+1)}
  }
  for(const {hist,fp} of pins){maxPin=Math.max(maxPin,...hist.values());fpMax=Math.max(fpMax,...fp.values())}
  const labels=[...palette].sort((a,b)=>a<b?-1:a>b?1:0).map(String);A(JSON.stringify(labels)===JSON.stringify(w.palette)&&G.toString()===w.gcd&&maxPin===w.maxPin&&patterns.size===w.oppositePatterns&&fpMax===w.pinPatternMax,"archived exact spectra");
  out.push({n,K:labels.length,gcd:G.toString(),pointChecks,allPairs,completePairs,valuationChecks,gapChecks,maxPin,fpMax})
 }
 let fixed=[];
 for(const c of coupled.cases)for(const tag of ["bestAny","bestPrimitive"]){const w=c[tag];if(!w)continue;const q=BigInt(c.q),P=c.primes.map(x=>x.map(BigInt)),pts=[...w.A,...w.B].map(x=>({S:x.S,z:x.z.map(BigInt)})),n=w.nA;let pal=new Set(),G=0n,checks=0;
  for(let i=0;i<n;i++)for(let j=n;j<pts.length;j++){const a=pts[i],b=pts[j],v=N(a.z)+N(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);pal.add(v);G=gcd(G,v);for(let k=0;k<P.length;k++){const[p]=P[k],both=(a.S&b.S&(1<<k))!==0;A(both?v%p!==0n:v%(p*p)===0n,"fixed exact cross valuation");checks++}}
  const labels=[...pal].sort((a,b)=>a<b?-1:a>b?1:0).map(String);A(JSON.stringify(labels)===JSON.stringify(w.palette)&&G.toString()===w.gcd,"fixed archive match");fixed.push({rho:c.rho,mode:c.mode,tag,n,K:labels.length,pairs:n*n,checks})
 }
 return {kind:"independent exact arithmetic replay; research-only",variable:out,fixed}
}
const fs=require('fs');console.log(JSON.stringify(replaySquareCosets(JSON.parse(fs.readFileSync(process.argv[2]||'variable-orientation-crt.json','utf8')),JSON.parse(fs.readFileSync(process.argv[3]||'coupled-erasure.json','utf8'))),null,2));
