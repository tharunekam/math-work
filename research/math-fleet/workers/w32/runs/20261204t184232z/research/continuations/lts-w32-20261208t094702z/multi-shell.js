function multiShell(){
 const A=(x,s)=>{if(!x)throw Error(s)},abs=x=>x<0n?-x:x,mod=(x,p)=>(x%p+p)%p,N=z=>z[0]*z[0]+z[1]*z[1],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=z=>[z[0],-z[1]],scale=(a,t)=>a.map(x=>x*t),prod=xs=>xs.reduce((a,b)=>a*b,1n),gm=xs=>xs.reduce(mul,[1n,0n]),sq=z=>mul(z,z);
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 function inv(a,p){a=mod(a,p);let b=p,x=1n,y=0n;while(b){let k=a/b;[a,b]=[b,a-k*b];[x,y]=[y,x-k*y]}A(a===1n,"inverse");return mod(x,p)}
 function pow(a,e,p){let v=1n;a=mod(a,p);while(e){if(e&1n)v=v*a%p;a=a*a%p;e>>=1n}return v}
 function prime64(n){if(n<2n||n>=2n**64n)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n===p)return true;if(n%p===0n)return false}let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++}for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){if(a%n===0n)continue;let x=pow(a,d,n);if(x===1n||x===n-1n)continue;let ok=false;for(let i=1;i<s;i++){x=x*x%n;if(x===n-1n){ok=true;break}}if(!ok)return false}return true}
 const P=10009n,P2=P*P,piP=[3n,100n],W=[[1n,2n],[3n,2n],[1n,4n]],wp=W.map(N),M0=prod(wp);
 function sqrtP2(x){x=mod(x,P2);for(let a=1n;a<P;a++)if(mod(a*a-x,P)===0n){const t=mod((x-a*a)/P*inv(2n*a,P),P),v=a+t*P;A(mod(v*v-x,P2)===0n,"sqrt lift");return v}throw Error("no square")}
 const I0=mod(-piP[0]*inv(piP[1],P),P),I=I0+P*mod((-1n-I0*I0)/P*inv(2n*I0,P),P);
 A(N(piP)===P&&prime64(P)&&mod(I*I+1n,P2)===0n,"split conflict prime");
 const minus=z=>mod(z[0]-I*z[1],P2),plus=z=>mod(z[0]+I*z[1],P2),ratio=z=>mod(minus(z)*inv(plus(z),P2),P2);
 const used=new Set([P,...wp]),primes=[];
 function primeWithRatio(r,tag){const x=mod((1n+r)*inv(2n,P2),P2),y=mod((1n-r)*inv(2n*I,P2),P2);let tries=0;
   for(let t=0;t<=30;t++)for(let k=-t;k<=t;k++)for(let l=-t;l<=t;l++){if(Math.max(Math.abs(k),Math.abs(l))!==t)continue;const z=[x+BigInt(k)*P2,y+BigInt(l)*P2],p=N(z);tries++;if(used.has(p)||!prime64(p))continue;A(ratio(z)===mod(r,P2),"prescribed phase");used.add(p);primes.push({tag,z,p,r,tries});return z}throw Error("prime search "+tag)}
 const V=W.map((w,j)=>Array.from({length:4},(_,k)=>primeWithRatio(sqrtP2(ratio(w)),"comp-"+j+"-"+k)));
 const J=wp.map((p,j)=>primeWithRatio(sqrtP2(inv(p,P2)),"adjust-"+j));
 const basePhase=prod(J.map(ratio))%P2,desired=mod(-minus(piP)*inv(M0,P2),P);
 const w0=primeWithRatio(mod(desired*inv(basePhase,P2),P2),"fixed-anchor");
 const F=[piP,...W,...V.flat(),...J,w0],pList=F.map(N),q=prod(pList),Q=q/P,a=scale(piP,Q),aS=[1,...Array(F.length-1).fill(0)];
 const orient=(z,s)=>s===1?z:conj(z),factor=(z,s,e)=>s===0?[N(z)**BigInt(e/2),0n]:gm(Array.from({length:e},()=>orient(z,s)));
 const masks=[];for(let x=0;x<16;x++)masks.push(Array.from({length:4},(_,j)=>x&(1<<j)?1:-1));
 const leaves=[],shells=[];
 for(let miss=-1;miss<3;miss++){
  const M=miss<0?M0:M0/wp[miss],R=Q*M,start=leaves.length;
  for(let j=0;j<3;j++){if(miss>=0&&j!==miss)continue;for(const s of [-1,1]){
    const signs=[0,0,0];signs[j]=s;
    const wfac=W.map((w,k)=>factor(w,signs[k],k===miss?2:4));
    const options=V.map((_,k)=>masks.filter(m=>m.reduce((a,b)=>a+b,0)===-2*signs[k]*(k===miss?1:2)));
    for(const m0 of options[0])for(const m1 of options[1])for(const m2 of options[2]){
      const ms=[m0,m1,m2],adj=J.map((_,k)=>k===miss?-1:1),d=gm([...wfac,...V.flatMap((v,k)=>v.map((w,l)=>sq(orient(w,ms[k][l])))),...J.map((w,k)=>sq(orient(w,adj[k]))),sq(w0)]);
      A(N(d)===R*R,"exact radius");const z=add(a,d),S=[-1,...signs,...ms.flat(),...adj,1];
      A(minus(z)%P===0n&&plus(z)%P!==0n,"strict opposite conflict orientation");
      leaves.push({z,S,miss,R});
    }
  }}
  shells.push({miss,M,R,count:leaves.length-start});
 }
 A(leaves.length===1080,"count");const maxHeightNum=M0+101n;A(maxHeightNum*2n<P,"height <1/2");
 const points=[{z:a,S:aS,miss:-2,R:0n},...leaves];
 A(new Set(points.map(x=>x.z.join(","))).size===points.length,"distinct physical points");
 const first=leaves[0].z,Cplus=mod(plus(a)/P*inv(Q,P),P),Cminus=mod(minus(first)/P*inv(Q,P),P);
 const Cp=[mod((Cplus+Cminus)*inv(2n,P),P),mod((Cplus-Cminus)*inv(2n*I,P),P)],CQ=scale(piP,inv(P,Q)).map(x=>mod(x,Q));
 const C=CQ.map((x,k)=>x+Q*mod((Cp[k]-x)*inv(Q,P),P));
 function gdiv(z,d){const n=N(d),v=mul(z,conj(d));return v[0]%n===0n&&v[1]%n===0n}
 let strictChecks=0,maxHeight=0n;
 for(const t of points){const nz=N(t.z);if(nz>maxHeight)maxHeight=nz;A(nz>0n&&nz*P*P<=q*q*maxHeightNum*maxHeightNum,"height");
   const L=gm(F.map((w,k)=>t.S[k]===0?[N(w),0n]:orient(w,t.S[k])));
   A(gdiv(sub(scale(C,q),t.z),sq(L)),"common coupled target");
   for(let k=0;k<F.length;k++){const pos=gdiv(t.z,F[k]),neg=gdiv(t.z,conj(F[k]));A(t.S[k]===0?pos&&neg:t.S[k]===1?pos&&!neg:neg&&!pos,"strict actual word");strictChecks++}
 }
 function pairData(x,y){let O=1n,U=1n;for(let k=0;k<F.length;k++){if(x.S[k]*y.S[k]===-1)O*=pList[k];if(!x.S[k]&&!y.S[k])U*=pList[k]}return [O,U]}
 let seed=1193784n;function rand(n){seed=(seed*6364136223846793005n+1442695040888963407n)&((1n<<64n)-1n);return Number(seed%BigInt(n))}
 const shuffled=leaves.map((_,i)=>i+1);for(let i=shuffled.length-1;i>0;i--){const j=rand(i+1);[shuffled[i],shuffled[j]]=[shuffled[j],shuffled[i]]}
 const left=[0],right=[];for(let j=0;j<shuffled.length-1;j++)(j%2===0?right:left).push(shuffled[j]);A(left.length===540&&right.length===540,"balanced");
 const results=[];
 for(const n of [24,96,240,540]){
  const X=left.slice(0,n),Y=right.slice(0,n),palette=new Map(),pins=Array.from({length:2*n},()=>new Map());let G=0n,fpChecks=0,minP=null,maxMultiplicity=0,uniquePins=0,collisions=0,divChecks=0,rectangleChecks=0,thresholdPins=0,minWild=100,highConflictEdges=0,centralFibers=[],maxEdgeMultiplicity=0;
  for(const j of [...X,...Y])minWild=Math.min(minWild,points[j].S.filter(s=>s===0).length);
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const x=points[X[i]],y=points[Y[j]],v=N(sub(x.z,y.z));A(v>0n,"disjoint");G=gcd(G,v);const mult=(palette.get(v)||0)+1;palette.set(v,mult);maxEdgeMultiplicity=Math.max(maxEdgeMultiplicity,mult);
   let O=1n,U=1n;
   for(let k=0;k<F.length;k++){const p=pList[k],o=x.S[k]*y.S[k]===-1;A(o?v%p!==0n:v%(p*p)===0n,"exact fingerprint");if(o)O*=p;if(x.S[k]===0&&y.S[k]===0)U*=p;fpChecks++}
   A(O>1n&&v%(q*U/O)**2n===0n,"base norm divisor");if(minP===null||O<minP)minP=O;
   for(const [pin,other] of [[i,Y[j]],[n+j,X[i]]]){const m=pins[pin];if(!m.has(v))m.set(v,{O,others:[]});A(m.get(v).O===O,"same label fingerprint");m.get(v).others.push(other)}
  }
  const rect=new Set(),ln=x=>{const s=x.toString();return Math.log(Number(s.slice(0,15)))+Math.max(0,s.length-15)*Math.LN10};
  for(let i=0;i<2*n;i++){
   const pin=points[i<n?X[i]:Y[i-n]],Fprod=prod(pin.S.map((s,k)=>s===0?pList[k]:1n));let high=0,localMax=0;
   for(const [v,{O,others}] of pins[i]){
    const m=others.length;localMax=Math.max(localMax,m);maxMultiplicity=Math.max(maxMultiplicity,m);
    if(O*P>2n*maxHeightNum*Fprod){A(m===1,"amplified uniqueness");high+=m}
    if(q*q*O*O>4n*v*Fprod*Fprod)A(m===1,"radius uniqueness");
    if(i===0)centralFibers.push({v,m,O});
    if(m<2)continue;
    const w=ln(Fprod),T=Math.max(ln(P*O)-ln(2n*maxHeightNum),ln(q*O)-Math.log(2)-ln(v)/2);
    if(2*T>w+1e-9)A(m<=2*T/(2*T-w)+1e-7,"weighted Plotkin");
    for(let j=0;j<m;j++)for(let k=j+1;k<m;k++){
      const b=points[others[j]],c=points[others[k]], [X0,U]=pairData(b,c),d=N(sub(b.z,c.z)),aug=q*U*O/X0;
      A(q*U*O%X0===0n&&d%(aug*aug)===0n,"actual amplified norm divisor");
      A(X0*2n*maxHeightNum>=P*U*O,"actual amplified gap");A(q*q*O*O*U*U<=4n*v*X0*X0,"radius gap");
      for(let l=0;l<F.length;l++)if(b.S[l]*c.S[l]===-1)A(pin.S[l]===0,"conflict localized");
      divChecks++;if(i<n){const key=v+":"+Math.min(others[j],others[k])+":"+Math.max(others[j],others[k]);A(!rect.has(key),"actual equal-label rectangle exclusion");rect.add(key);rectangleChecks++}
    }
    collisions+=m*(m-1)/2;
   }
   if(localMax===1)uniquePins++;if(high>0)thresholdPins++;highConflictEdges+=high;
  }
  const shellCounts=ids=>Object.fromEntries([-2,-1,0,1,2].map(k=>[k,ids.filter(i=>points[i].miss===k).length]));
  results.push({n,K:palette.size,G,maxMultiplicity,uniquePins,collisions,divChecks,rectangleChecks,fpChecks,minP,minWild,thresholdPins,highConflictEdges,centralFibers,shellA:shellCounts(X),shellB:shellCounts(Y),maxEdgeMultiplicity,X:n===24?X:undefined,Y:n===24?Y:undefined});
 }
 return {kind:"actual balanced variable-wildcard multi-shell CRT experiments; research-only",P,piP,I,W,V,J,w0,pList,q,Q,C,a,maxHeight,maxHeightNum,shells,strictChecks,primes,results,pointCount:points.length,partitionSeed:1193784};
}
console.log(JSON.stringify(multiShell(),(k,v)=>typeof v==='bigint'?v.toString():v,2));
