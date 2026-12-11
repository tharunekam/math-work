function constantProfileExperiment(cases){
 const check=(p,m)=>{if(!p)throw Error(m)}, abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 const norm=([a,b])=>a*a+b*b, mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b], gp=a=>a.reduce(mul,[1n,0n]), key=a=>a.join(",");
 const split=p=>{for(let a=1n;a*a<p;a++)for(let b=1n;b*b<=p-a*a;b++)if(a*a+b*b===p)return[a,b];throw Error("split")};
 const prime=p=>{if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true};
 const val=(a,p)=>{check(a>0n,"zero");let v=0;while(a%p===0n){a/=p;v++}return v};
 const squared=(a,b)=>(a[0]-b[0])**2n+(a[1]-b[1])**2n;
 let results=[];
 for(let c of cases.filter(x=>x.k===2)){
  const A=c.coordinateDigestInput.A.map(a=>({...a,xy:a.xy.map(BigInt)})), B=c.coordinateDigestInput.B.map(b=>({...b,xy:b.xy.map(BigInt)})),Q=BigInt(c.Q),N=c.baseN;
  const aux=[];for(let p=5n;aux.length<6;p+=4n)if(prime(p)&&Q%p!==0n&&[...A,...B].every(a=>norm(a.xy)%p!==0n))aux.push(p);
  for(let b=1;b<=3;b++){
   let ps=aux.slice(0,2*b),fs=ps.map(split),M=2**b,P=ps.reduce((x,y)=>x*y,1n),n=N*M;
   const factor=(word,second)=>gp(fs.map((f,i)=>{let p=ps[i],idx=second?i-b:i;if(idx<0||idx>=b)return[p,0n];return word&(1<<idx)?mul(f,f):mul(conj(f),conj(f))}));
   let Fa=Array.from({length:M},(_,i)=>factor(i,false)),Fb=Array.from({length:M},(_,i)=>factor(i,true));
   const lift=(C,F)=>F.flatMap((f,j)=>C.map(a=>({...a,xy:mul(a.xy,f),j})));
   let AA=lift(A,Fa),BB=lift(B,Fb),controlB=lift(B,Fa);
   for(let v of [...Fa,...Fb])check(norm(v)===P*P,"same radius");
   for(let Bx of [BB,controlB])check(new Set([...AA,...Bx].map(a=>key(a.xy))).size===2*n,"disjoint");
   let pal=new Set(),ctrl=new Set(),fp=new Set(),controlFp=new Set(),fixedEdge=new Set(),g=0n,gc=0n,minPin=n,maxRadius=0n,checks=0;
   for(let a of [...AA,...BB]){let u=norm(a.xy);if(u>maxRadius)maxRadius=u}
   for(let ai=0;ai<n;ai++){const a=AA[ai],row=new Set();for(let bi=0;bi<n;bi++){let b=BB[bi],v=squared(a.xy,b.xy);check(v%(Q*P)===0n,"normalized integer");v/=Q*P;pal.add(v);g=gcd(g,v);row.add(v);
      for(let p of ps){check(v%p!==0n,"constant valuation");checks++}
      let R=BigInt(b.support);check(gcd(v,Q)===R,"exact support");
      fp.add(b.support);
      if(ai%N===0&&bi%N===0)fixedEdge.add(v);
      let w=squared(a.xy,controlB[bi].xy);check(w%Q===0n,"control normalization");w/=Q;ctrl.add(w);gc=gcd(gc,w);controlFp.add(ps.map(p=>val(w,p)).join(",")+":"+b.support);
     }minPin=Math.min(minPin,row.size)}
   check(fixedEdge.size>=M*M/2,"signed difference actual norm bound");
   results.push({seed:c.seed,baseN:N,b,n,auxiliaryPrimes:ps.map(String),factors:fs.map(v=>v.map(String)),Q:c.Q,P:String(P),palette:pal.size,control:ctrl.size,constantFingerprintCount:fp.size,controlFingerprintCount:controlFp.size,fixedEdgeLabels:fixedEdge.size,minPin,normalizedGcd:String(g),controlRawGcdOverQ:String(gc),maxRadiusSquared:String(maxRadius),subperiod:maxRadius<Q**4n,radiusRatio:Math.sqrt(Number(maxRadius))/Number(Q*Q),mixedEdges:n*n,primeChecks:checks});
  }
 }
 return results;
}
const fs=require('fs'); console.log(JSON.stringify(constantProfileExperiment(JSON.parse(fs.readFileSync(process.argv[2]||'rotation-ladder.json','utf8'))),null,2));
