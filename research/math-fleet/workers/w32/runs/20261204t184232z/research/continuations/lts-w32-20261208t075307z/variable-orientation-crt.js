function variableOrientationCRT(){
 const A=(x,m)=>{if(!x)throw Error(m)},mod=(x,p)=>(x%p+p)%p,N=z=>z[0]*z[0]+z[1]*z[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=z=>[z[0],-z[1]],prod=a=>a.reduce((x,y)=>x*y,1n);
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
 function inv(a,p){let b=p,x=1n,y=0n;a=mod(a,p);while(b){const q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}A(a===1n,"inverse");return mod(x,p)}
 function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
 function block(lo,c){const out=[];for(let p=lo;out.length<c;p++)if(p%4===1&&prime(p)){for(let y=2;y*y<p;y+=2){let x=Math.floor(Math.sqrt(p-y*y));if(x%2===1&&x*x+y*y===p){out.push([BigInt(p),BigInt(x),BigInt(y)]);break}}}return out}
 function round(x,q){return x<0n?-((-x+q/2n)/q):(x+q/2n)/q}
 function reduce(z,L){const q=N(L),w=mul(z,conj(L)),v=mul(L,w.map(x=>round(x,q)));return [z[0]-v[0],z[1]-v[1]]}
 function patterns(P,first,negCap,wilds){
  const words=[];
  function walk(i,S,L,neg,wild){
   if(i===P.length){if(!first||wild!==-1)words.push({S,L,wild});return}
   const[p,x,y]=P[i];
   walk(i+1,S.concat(1),mul(L,[x,-y]),neg,wild);
   if(neg<negCap)walk(i+1,S.concat(-1),mul(L,[x,y]),neg+1,wild);
   if(first&&wild===-1&&wilds.includes(i))walk(i+1,S.concat(0),mul(L,[p,0n]),neg,i);
  }
  walk(0,[],[1n,0n],0,-1);return words;
 }
 let seed=274932781n;function rand64(){seed=(seed*6364136223846793005n+1442695040888963407n)&((1n<<64n)-1n);return seed}
 function rand(q){let x=0n;for(let i=0;i<Math.ceil(q.toString(2).length/64)+1;i++)x=(x<<64n)+rand64();return x%q}
 function config(los,cnt,rhoD,attempts){
  const P=los.map(lo=>block(lo,cnt)),flat=P.flat(),q=prod(flat.map(x=>x[0])),rhoN=1n,roots=flat.map(([p,x,y])=>mod(-x*inv(y,p),p)),loc=P.map((a,j)=>patterns(a,j===0,2,[0,1,2]));let total=loc.reduce((a,b)=>a*b.length,1),tries=[],best=null;
  for(let attempt=0;attempt<attempts;attempt++){
   const C=[rand(q),rand(q)],target=C.map(x=>q*x),pts=[];let visited=0,heightPass=0,strictReject=0;
   function walk(j,S,L,wild){
    if(j<loc.length){for(const x of loc[j])walk(j+1,S.concat(x.S),mul(L,x.L),j===0?x.wild:wild);return}
    visited++;const z=reduce(target,mul(L,L));
    if(N(z)*rhoD*rhoD>q*q||N(z)===0n)return;heightPass++;
    for(let i=0;i<S.length;i++){
      const [p]=flat[i],I=roots[i],v=mod(z[0]+BigInt(S[i])*I*z[1],p);
      if(S[i]!==0&&v===0n){strictReject++;return}
      if(S[i]===0)A(z[0]%p===0n&&z[1]%p===0n,"full p");
    }
    pts.push({S,z,wild})
   }
   walk(0,[],[1n,0n],-1);A(visited===total,"enumeration count");A(new Set(pts.map(p=>p.z.join(","))).size===pts.length,"strict word uniqueness");
   const poolWild=[...new Set(pts.map(p=>p.wild))],poolSigns=flat.map((_,i)=>[...new Set(pts.map(a=>a.S[i]))]);
   tries.push({C:C.map(String),visited,heightPass,strictReject,points:pts.length,poolWild,poolSigns});
   if(pts.length<4)continue;
   // Balance, retaining multiple wildcard types and primitive mixed spectra if possible.
   for(let j=0;j<Math.min(100,pts.length*2);j++){
    let a=pts.slice();for(let i=a.length-1;i>0;i--){const k=Number(rand(BigInt(i+1)));[a[i],a[k]]=[a[k],a[i]]}
    let n=Math.floor(a.length/2),X=a.slice(0,n),Y=a.slice(n,2*n);
    const wildX=new Set(X.map(x=>x.wild)),wildY=new Set(Y.map(x=>x.wild));
    if(wildX.size<2||wildY.size<2)continue;
    let primitive=flat.every((_,i)=>[1,-1].some(s=>X.some(x=>x.S[i]===s)&&Y.some(y=>y.S[i]===-s)));
    if(!primitive)continue;
    const score=n;
    if(best&&best.n>=score)break;
    let palette=new Set(),G=0n,checks=0,covered=0,minCovered=Array(P.length).fill(Infinity),maxN=0n,maxPin=0,oppositePatterns=new Set(),pinPatternMax=0,allPairsConflicts=0;
    for(const z of [...X,...Y])if(N(z.z)>maxN)maxN=N(z.z);
    for(const x of X){
     const hist=new Map(),fp=new Map();
     for(const y of Y){
      const L0=N([x.z[0]-y.z[0],x.z[1]-y.z[1]]);A(L0>0n,"mixed disjoint");palette.add(L0);G=gcd(G,L0);hist.set(L0,(hist.get(L0)||0)+1);let pattern=[],mass=Array(P.length).fill(0);
      for(let i=0;i<flat.length;i++){
       const[p]=flat[i],opp=x.S[i]*y.S[i]===-1;pattern.push(opp?1:0);checks++;A(opp?L0%p!==0n:L0%(p*p)===0n,"actual ternary fingerprint");if(!opp){covered++;mass[Math.floor(i/cnt)]+=Math.log(Number(p))/Number(p)}
      }
      const key=pattern.join("");A(key.includes("1"),"nonzero conflict");oppositePatterns.add(key);fp.set(key,(fp.get(key)||0)+1);
      mass.forEach((v,i)=>{if(v<minCovered[i])minCovered[i]=v})
     }
     maxPin=Math.max(maxPin,...hist.values());pinPatternMax=Math.max(pinPatternMax,...fp.values())
    }
    for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++){A(pts[i].S.some((s,k)=>s*pts[j].S[k]===-1),"all-pool subcube disjoint");allPairsConflicts++}
    A(flat.every(([p])=>G%p!==0n),"primitive gcd");A(pinPatternMax<=2,"one wildcard pin conflict fibers");A(2*palette.size>=n,"actual palette lower");A(palette.size>=oppositePatterns.size,"necessary patterns");
    const points=Z=>Z.map(({S,z,wild})=>({S,z:z.map(String),wild}));
    best={n,C:C.map(String),K:palette.size,gcd:String(G),maxN:String(maxN),q:String(q),rhoD:String(rhoD),checks,covered,minCovered,maxPin,oppositePatterns:oppositePatterns.size,pinPatternMax,allPairsConflicts,wildX:[...wildX],wildY:[...wildY],X:points(X),Y:points(Y),palette:[...palette].sort((a,b)=>a<b?-1:a>b?1:0).map(String)}
    break;
   }
  }
  return {los,cnt,rhoD:String(rhoD),q:String(q),primes:P.map(a=>a.map(x=>x.map(String))),patternsPerBlock:loc.map(a=>a.length),tries,best}
 }
 return {kind:"variable-orientation square-coset actual palettes; research only",configs:[config([5,101,1009,10009],5,10n,3),config([5,101,1009,10009],6,25n,2)]}
}
console.log(JSON.stringify(variableOrientationCRT(),null,2));
