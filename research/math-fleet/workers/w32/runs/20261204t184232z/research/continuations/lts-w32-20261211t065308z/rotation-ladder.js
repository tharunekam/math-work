function ladderExperiment(){
 const check=(p,msg)=>{if(!p)throw Error(msg)};
 const abs=a=>a<0n?-a:a, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 const norm=([a,b])=>a*a+b*b, mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b], scale=(a,c)=>a.map(x=>x*c), sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], key=a=>a.join(",");
 const product=a=>a.reduce((x,y)=>x*y,1n), gp=a=>a.reduce(mul,[1n,0n]), power=(a,k)=>gp(Array(k).fill(a));
 const split=p=>{for(let a=1n;a*a<p;a++)for(let b=1n;b*b<=p-a*a;b++)if(a*a+b*b===p)return[a,b];throw Error("split")};
 const q=5n, pi=[2n,1n], bar=conj(pi), T=100000880001937n, buffer=[10000044n,1n];
 check(norm(buffer)===T,"buffer norm");
 const vp=(a)=>{check(a>0n,"zero distance");let v=0;while(a%q===0n){a/=q;v++}return v};
 function mask(size,ps){let W=[];for(let s=1;W.length<size;s++)for(let a=-s;a<=s;a++)for(let b=-s;b<=s;b++){if(Math.max(Math.abs(a),Math.abs(b))!==s)continue;let w=[BigInt(a),BigInt(b)];if(ps.every(p=>norm(w)%p!==0n)&&W.length<size)W.push(w)}return W}
 let cases=[];
 for(const [r0,s0,J,Ks] of [[[13],[101],4,[2,4,6]],[[13,17],[101,109],4,[2,4,6]],[[13,17],[101,109],6,[3]]]){
  const r=r0.map(BigInt),s=s0.map(BigInt),ps=[...r,...s,T], factors=[...r,...s].map(split).concat([buffer]), Q=product(ps), R=product(r),S=product(s),m=2**ps.length,N=m*J,W=mask(N/2,[q,...ps]), A=[],B=[];
  for(let h=0;h<m;h++){let U=gp(factors.map((z,i)=>h&(1<<i)?conj(z):z));for(let w of W.slice(0,J))A.push({xy:mul(mul(U,U),w),h,support:h<m/2?R:S})}
  for(const support of [R,S])for(let w of W)B.push({xy:scale(w,Q*support),support});
  check(A.length===N&&B.length===N&&new Set([...A,...B].map(a=>key(a.xy))).size===2*N,"base disjointness");
  check([...A,...B].every(a=>norm(a.xy)%q!==0n),"q units");
  for(let a of A)for(let p of ps)check(norm(a.xy)%(p*p)===0n&&!(a.xy[0]%p===0n&&a.xy[1]%p===0n),"square orientation");
  for(let b of B)for(let p of ps)check((norm(b.xy.map(x=>x/Q))%p===0n)===(b.support%p===0n),"B support");
  let baseG=0n,basePal=new Set();for(let a of A)for(let b of B){let d=norm(sub(a.xy,b.xy));check(d%Q===0n,"base normalization");d/=Q;baseG=gcd(baseG,d);basePal.add(d)}
  // Base may have common parity or additional gcd; verify full gcd separately.
  const baseProjection={};for(let support of [R,S]){let Z=B.filter(b=>b.support===support).map(b=>b.xy.map(x=>x/Q));let diam=0n;for(let z of Z)for(let z1 of Z){let d=norm(sub(z,z1));if(d>diam)diam=d}
    baseProjection[String(support)]={diameterSquared:String(diam),threshold:String(Q*support**3n),injective:diam<Q*support**3n};}
  for(let k of Ks){
   let f=Array.from({length:k+1},(_,j)=>mul(power(pi,j),power(bar,k-j))), n=N*(k+1), max=0n;
   const phase=j=>power([0n,1n],Math.floor(j/2)%4);
   const lift=(a,twist)=>f.flatMap((u,j)=>a.map(v=>({...v,j,xy:mul(twist?mul(u,phase(j)):u,v.xy)})));
   let x=lift(A,false),y=lift(B,false),cx=lift(A,true),cy=lift(B,true);
   for(let p of [...x,...y])if(norm(p.xy)>max)max=norm(p.xy);
   for(let [aa,bb] of [[x,y],[cx,cy]])check(new Set([...aa,...bb].map(a=>key(a.xy))).size===2*n,"lift distinct");
   let palette=new Set(),control=new Set(),signed=Array.from({length:k+1},()=>new Set()),off=new Map(),g=0n,minPin=n,endpointMin=n,maxPinMult=0,checks=0;
   for(let a of x){let row=new Map();for(let b of y){let d=norm(sub(a.xy,b.xy));check(d%Q===0n,"normalization");d/=Q;palette.add(d);g=gcd(g,d);let delta=Math.abs(a.j-b.j);check(delta===0?vp(d)>=k:vp(d)===k-delta,"q valuation");signed[delta].add(d);for(let p of ps){check((d%p===0n)===(b.support%p===0n),"label support");checks++}row.set(d,(row.get(d)||0)+1);
     if(a.support!==b.support){let old=off.get(d)||0n;off.set(d,old|(1n<<BigInt(a.j*(k+1)+b.j)))}
    }minPin=Math.min(minPin,row.size);if(a.j===0)endpointMin=Math.min(endpointMin,row.size);for(let f of row.values())maxPinMult=Math.max(maxPinMult,f)}
   for(let a of cx)for(let b of cy){let d=norm(sub(a.xy,b.xy));check(d%Q===0n,"control normalization");control.add(d/Q)}
   let independent=0, profileCounts=[];for(let d=0;d<=k;d++){let u=power(pi,d),v=power(bar,d),P=new Set(),weight=q**BigInt(k-d);
     for(let a of A)for(let b of B){for(let [left,right] of d===0?[[u,v]]:[[u,v],[v,u]]){let w=mul(left,a.xy),z=mul(right,b.xy);let nrm=norm(w)+norm(z)-2n*(w[0]*z[0]+w[1]*z[1]);check(nrm%Q===0n,"profile normalization");P.add(nrm/Q*weight)}}
     check(P.size===signed[d].size&&[...P].every(v=>signed[d].has(v)),"complete signed profile replay");independent+=P.size;profileCounts.push(P.size)}
   check(independent===palette.size,"valuation partition exact");
   const offTransport=[...off.values()].filter(v=>(v&(v-1n))!==0n).length;
   cases.push({seed:[r0,s0],Q:String(Q),R:String(R),S:String(S),q:String(q),J,baseN:N,baseK:basePal.size,baseGcd:String(baseG),k,n,palette:palette.size,control:control.size,profileCounts,upper:(2*k+1)*N*N,offSupportTransportLabels:offTransport,allOffSupportLabels:off.size,minPin,endpointMin,maxPinMult,normalizedGcd:String(g),maxRadiusSquared:String(max),subperiod:max<Q**4n,radiusRatio:Math.sqrt(Number(max))/Number(Q*Q),baseProjection,checks,mixedEdges:n*n,coordinateDigestInput:{A:A.map(a=>({xy:a.xy.map(String),h:a.h,support:String(a.support)})),B:B.map(b=>({xy:b.xy.map(String),support:String(b.support)}))}});
  }
 }
 return cases;
}
console.log(JSON.stringify(ladderExperiment(),null,2));
