// Independent replay: do not import the generator. Node.js, JSON on stdin.
const input=JSON.parse(require("fs").readFileSync(0,"utf8"));
const B=BigInt, gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a, N=([a,b])=>a*a+b*b, eq=(x,y)=>x[0]===y[0]&&x[1]===y[1], mod=(a,p)=>(a%p+p)%p;
const vec=x=>x.map(B), normsum=(a,b)=>N(a)+N(b)+2n*(a[0]*b[0]+a[1]*b[1]);
const pow=(a,n,p)=>{let t=1n;for(;n;n/=2n,a=a*a%p)if(n%2n)t=t*a%p;return t};
const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
let total={mixed:0,primeEdges:0,pointChecks:0,witnesses:0,certificates:0};
for(let c of input){
 const Q=B(c.Q),r=B(c.r),q=B(c.q),s=B(c.cert.p),delta=vec(c.cert.pi),ps=c.ps.map(B),ios=c.ios.map(B);
 assert(s===B(c.cert.k)*(1n<<B(c.cert.m))+1n&&B(c.cert.k)<(1n<<B(c.cert.m))&&B(c.cert.k)%2n===1n&&pow(B(c.cert.a),(s-1n)/2n,s)===s-1n&&N(delta)===s,"Proth certificate");total.certificates++;
 assert(q===Q*r*s&&ps.reduce((a,p)=>a*p,1n)===Q,"q");
 const check=(P,expected,primitive)=>{
  P=P.map(vec);let seen=new Set(P.map(v=>v.join(",")));assert(seen.size===P.length&&P.every(v=>!seen.has(v.map(x=>-x).join(","))),"balanced disjoint");
  let labels=new Set(),G=0n,X=P.reduce((x,v)=>N(v)>x?N(v):x,0n),def=0,maxF=0;
  for(let j=0;j<ps.length;j++){let p=ps[j],i=ios[j];assert(mod(i*i,p)===p-1n,"root");let d=[mod(delta[0]-i*delta[1],p),mod(delta[0]+i*delta[1],p)];
   for(let k=0;k<P.length;k++){let a=P[k],sel=c.words[k>>1][Math.floor(j/4)]===j%4;assert(mod(a[0]-i*a[1],p)===mod(d[0]*(sel?-2n:0n),p)&&mod(a[0]+i*a[1],p)===mod(d[1]*(sel?1n:-1n),p),"point residues");total.pointChecks++}}
  for(let i=0;i<P.length;i++){let f=new Map();for(let k=0;k<P.length;k++){let L=normsum(P[i],P[k]);assert(L>0n,"positive");labels.add(L);G=gcd(G,L);f.set(L,(f.get(L)||0)+1);total.mixed++;
    for(let j=0;j<ps.length;j++){let both=c.words[i>>1][Math.floor(j/4)]===j%4&&c.words[k>>1][Math.floor(j/4)]===j%4;assert((L%ps[j]!==0n)===both,"complete target erasure");total.primeEdges++}
   }def+=P.length-f.size;maxF=Math.max(maxF,...f.values())}
  assert(labels.size===expected.K&&G===B(expected.gcd)&&X===B(expected.X)&&def===expected.pinDeficit&&maxF===expected.maxFiber&&X<q*q&&(!primitive||G===1n),"stats");
  return P;
 };
 let A=check(c.A,c.stats,true);check(c.control,c.controlStats,false);
 for(let w of c.witnesses){let T=B(w.T),g=vec(w.g),D=1n+T*T,L=normsum(A[2*w.a],A[2*w.ib]);assert(L===normsum(A[2*w.a],A[2*w.ic])&&L===s*N(g)*D,"pin witness");
  let C=1n,C0=1n,E=1n;for(let j=0;j<ps.length;j++){let p=ps[j],k=Math.floor(j/4),a=c.words[w.a][k],b=c.words[w.ib][k],d=c.words[w.ic][k];if((b===j%4)!==(d===j%4)){E*=p;assert(a!==j%4,"pin not repeated")}else{C*=p;if(!(a===j%4&&b===j%4))C0*=p}}
  assert(C===B(w.C)&&C0===B(w.C0)&&E===B(w.E)&&D===B(w.D)&&D%E===0n&&4n*D>=C*C&&L%(C0*D)===0n&&16n*B(c.stats.X)>=C0*C*C,"budget");total.witnesses++;
 }
}
console.log(JSON.stringify(total,null,2));
