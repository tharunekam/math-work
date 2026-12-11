function rationalBlockExperiment(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],cj=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,mod=(a,p)=>(a%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const check=(v,m)=>{if(!v)throw Error(m)};
 const inv=(a,p)=>{let x=1n,y=0n,b=p;while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}check(a===1n,"inverse");return mod(x,p)};
 function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
 function splitPrimeAbove(x){let p=Math.ceil(x);while(!(p%4===1&&prime(p)))p++;for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [BigInt(a),BigInt(b)]}throw Error("no factor")}
 function run(fs,L){
  let F=fs.map(x=>x.map(BigInt)),P=F.map(N),b=F.length/2;check(P.every((p,j)=>prime(Number(p))&&(j===0||p>P[j-1])),"split primes sorted");
  let R=P.filter((_,j)=>j%2===0).reduce((a,p)=>a*p,1n),S=P.filter((_,j)=>j%2===1).reduce((a,p)=>a*p,1n);
  const bound=(S*BigInt((L+2)**2*b*b)+R-1n)/R;
  const buf=splitPrimeAbove(Number(bound>P[P.length-1]?bound:P[P.length-1]+1n));F.push(buf);P.push(N(buf));
  const T=P[P.length-1],Q=R*S*T,m=2**P.length;
  const U=Array.from({length:m},(_,h)=>F.reduce((a,f,j)=>mul(a,h&(1<<j)?cj(f):f),[1n,0n])),rr=U.map(([a,c])=>mod(-c*inv(mod(a,Q),Q),Q));
  const localT=U.map((_,h)=>F.map((f,j)=>{let [a,c]=h&(1<<j)?cj(f):f;return mod(-a*inv(mod(c,P[j]),P[j]),P[j])}));
  const a=[],bb=[];for(let h=0;h<m;h++)for(let j=1;j<=L;j++){
   const x=rr[h]+Q*BigInt(j);a.push({h,j,z:mul(U[h],[x,1n])});bb.push({h,j,z:mul(U[h],[x,-1n])})
  }
  function count(constructed){
   const B=bb.map(v=>{let scale=constructed?(v.h&(1<<(P.length-1))?S:R):1n;return {...v,scale,z:v.z.map(x=>scale*x)}});
   check(new Set([...a,...B].map(v=>v.z.join(","))).size===2*m*L,"disjoint");
   let K=new Set(),g=0n,R2=0n,supports=new Set(),localSupport=new Set(),rowMax=0,off=0,residueChecks=0,weightedChecks=0,zmin=Infinity,zmax=0,omin=Infinity,omax=0,maxMultiplicity=0,localSet=new Set(),pinMin=Infinity;
   const Zproducts=new Set();
   for(const v of [...a,...B])if(N(v.z)>R2)R2=N(v.z);
   for(const v of B){
    check(v.z.every(x=>x%Q===0n),"B/Q integral");let z=v.z.map(x=>x/Q),Z=1n,UU=1n,O=0,zcount=0;
    for(let j=0;j<P.length;j++){let p=P[j],t=localT[v.h][j],w=mod(z[0]+z[1]*t,p),w2=mod(z[0]-z[1]*t,p);if(!w&&!w2){Z*=p;zcount++}else if(w&&w2)UU*=p;else O++}
    check(Z===v.scale,"exact rational divisor product");
    Zproducts.add(String(Z));zmin=Math.min(zmin,zcount);zmax=Math.max(zmax,zcount);omin=Math.min(omin,O);omax=Math.max(omax,O);
    const rows=new Map(),pin=new Set(),axis=new Set();
    for(const p of a){
     const raw=N([p.z[0]-v.z[0],p.z[1]-v.z[1]]);check(raw%Q===0n&&raw>0n,"actual label");let d=raw/Q;K.add(d);pin.add(d);g=gcd(g,d);let supp=1n;
     for(let j=0;j<P.length;j++){let pp=P[j],t=localT[p.h][j],c=cj(U[p.h]);let e=mod(2n*t*(c[0]+c[1]*t)*(z[0]+z[1]*t),pp);check(d%pp===e,"split residue");if(e===0n)supp*=pp;residueChecks++}
     supports.add(String(supp));check(supp%v.scale===0n,"rational divisor support");
     if(p.h===v.h){check(supp===v.scale,"exact local support");localSupport.add(String(supp));localSet.add(d)}
     if(!axis.has(p.h)){axis.add(p.h);let r=d%Q;rows.set(r,(rows.get(r)||0)+1)}
    }
    pinMin=Math.min(pinMin,pin.size);let mx=Math.max(...rows.values());rowMax=Math.max(rowMax,mx);check(mx<=4*2**zcount,"conditioned bound");if(UU>1024n*Z**3n){check(mx<=4,"weighted bound");weightedChecks++}
   }
   check(g===1n,"primitive spectrum");
   return {K:K.size,gcd:g,R2,subperiod:R2<Q**4n,supports:supports.size,localSupports:[...localSupport],localLabels:localSet.size,zmin,zmax,omin,omax,Zproducts:[...Zproducts],rowMax,pinMin,residueChecks,weightedChecks,edges:a.length*B.length};
  }
  return {F,P,R,S,T,Q,b,L,n:m*L,constructed:count(true),control:count(false)};
 }
 const X=[[2,1],[3,2],[4,1],[5,2],[6,1],[10,1]],Y=[[3,2],[4,1],[10,1],[10,3],[20,1],[20,3]];
 return [X.slice(0,2),X.slice(0,4),X,Y.slice(0,2),Y.slice(0,4),Y].map(f=>run(f,3));
}
console.log(JSON.stringify(rationalBlockExperiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
