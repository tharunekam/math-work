function replayPower(cases){
 const nrm=([x,y])=>x*x+y*y,product=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 function testPrime(n){
  if(n>=2n**64n||n<3n||n%2n===0n)return false;
  let r=n-1n,s=0;while(r%2n===0n){r/=2n;s++}
  for(let a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){
   if(a===n)continue;let t=1n,cur=a%n;for(let b=r;b;b/=2n){if(b%2n)t=t*cur%n;cur=cur*cur%n}
   if(t===1n||t===n-1n)continue;let passes=false;for(let i=1;i<s;i++){t=t*t%n;if(t===n-1n){passes=true;break}}if(!passes)return false;
  }return true;
 }
 let fields=0,edges=0,primeTests=0,certificateChecks=0,witnesses=0,supportChecks=0;
 const seen=new Set();
 for(const e of cases){
  const [u,v]=e.gamma.map(BigInt),D=BigInt(e.D),R2=BigInt(e.R2),L=BigInt(e.label),cs=e.cs.map(c=>c.map(BigInt)),buf=e.buffers.map(c=>c.map(BigInt)),g=e.g;
  if(u*u+v*v!==D||L!==2n*(u-v)**2n*(1n+4n*D*D)**BigInt(e.k))throw Error("seed");
  for(const b of buf){const p=nrm(b);if(p<=R2||p===D)throw Error("buffer size");if(!seen.has(p)){if(!testPrime(p))throw Error("not prime");seen.add(p);primeTests++}}
  for(const [x,y] of cs){if(D*(1n+x*x+y*y)-2n*((u*u-v*v)*x+2n*u*v*y)!==L)throw Error("norm expansion");certificateChecks++}
  for(const control of [false,true]){
   const P=[],words=[];
   for(let mask=0;mask<2**g;mask++){let w=[1n,0n];for(let j=0;j<g;j++){const [a,b]=buf[j];w=product(w,[a,mask&(1<<j)?-b:b])}words.push(w)}
   for(const w of words){
    const [a,b]=product(w,[u,v]);P.push([a,b],[-a,-b]);
    for(const [x,y0] of cs){const y=control?-y0:y0;const [r,s]=product(w,[u*x+v*y,u*y-v*x]);P.push([s,-r],[-s,r])}
   }
   const n=P.length,m=2*(e.m+1),S=new Set(P.map(String));if(S.size!==n||P.some(([x,y])=>S.has(String([-y,x]))))throw Error("point overlap");
   let G=0n,palette=new Set(),first=new Map(),des=0,checks=0;
   const dotDistance=([a,b],[c,d])=>a*a+b*b+c*c+d*d+2n*(a*d-b*c);
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){const d=dotDistance(P[i],P[j]);palette.add(d);G=gcd(G,d);edges++;if(i===0){const mask=Math.floor(j/m);for(let b=0;b<g;b++){const actual=d%nrm(buf[b])===0n;if(actual===Boolean(mask&(1<<b)))throw Error("support");checks++}if(mask!==0){if(first.has(d)&&first.get(d).mask!==mask)throw Error("word overlap");const k=first.get(d)||{mask,count:0};k.count++;if(k.count>4)throw Error("capacity");first.set(d,k)}}}
   for(let w=0;w<words.length;w++){const i=w*m;if(cs.every((c,j)=>dotDistance(P[i],P[i+2+2*j])===L*nrm(words[0])))des++}
   const Q=D*nrm(words[0]),rr=P.reduce((r,p)=>nrm(p)>r?nrm(p):r,0n);
   if(rr!==Q*R2||Q.toString()!==e.Q)throw Error("radius");
   const got={n,K:palette.size,gcd:String(G),subperiod:rr<Q*Q,firstNonzeroWordLabels:first.size,witnesses:des,predicates:checks,edges:n*n};
   const want=control?e.control:e.constructed;for(const [k,v] of Object.entries(got)){if(v!==want[k])throw Error("field "+k);fields++}
   witnesses+=des;supportChecks+=checks;
  }
 }
 return {cases:cases.length*2,edges,fields,primeTests,certificateChecks,witnesses,supportChecks};
}
console.log(JSON.stringify(replayPower(require('./power-fibers.json')),null,2));
