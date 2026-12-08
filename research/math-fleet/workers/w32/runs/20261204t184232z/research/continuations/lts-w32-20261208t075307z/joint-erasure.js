function jointErasureExperiment(){
const check=(x,m)=>{if(!x)throw Error(m)},mod=(x,p)=>(x%p+p)%p, gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x<0n?-x:x},N=([x,y])=>x*x+y*y,mul=([x,y],[a,b])=>[x*a-y*b,x*b+y*a],prod=a=>a.reduce((x,y)=>x*y,1n);
function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
function block(lo,n){let out=[];for(let p=lo;out.length<n;p++)if(p%4===1&&prime(p)){for(let y=2;y*y<p;y+=2){let x=Math.floor(Math.sqrt(p-y*y));if(x*x+y*y===p&&x%2===1){out.push([BigInt(p),BigInt(x),BigInt(y)]);break}}}return out}
function inv(x,p){let a=mod(x,p),b=p,s=1n,t=0n;while(b){let q=a/b;[a,b]=[b,a-q*b];[s,t]=[t,s-q*t]}check(a===1n,"inverse");return mod(s,p)}
function choose(a,d){if(d===0)return [[]];if(a.length<d)return [];return [...choose(a.slice(1),d-1).map(x=>[a[0],...x]),...choose(a.slice(1),d)]}
function build(h,k,L,earlyLo,termLo,t=2){
 const early=earlyLo.map(lo=>block(lo,L)),terminal=termLo.map(lo=>block(lo,h*t));check(k===terminal.length&&k<=h&&prime(h)&&L<=2**(2*early.length)&&L%2===0,"parameters");
 // Keep the historical repeated-erasure prime in terminal group 1.
 if(termLo[0]===2677){check(terminal[0][0][0]===2677n,"2677");[terminal[0][0],terminal[0][t]]=[terminal[0][t],terminal[0][0]]}
 const all=[...early.flat(),...terminal.flat()],q=prod(all.map(x=>x[0])),fac=new Map(all.map(([p,x,y])=>[p,[x,y]]));check(fac.size===all.length,"disjoint blocks");
 let A=[],B=[],R2=prod(early.map(P=>P[P.length-1][0]**2n)),groups=[];
 for(let g0=0;g0<h;g0++)for(let g1=0;g1<h;g1++){
  const g=g0*h+g1,word=Array.from({length:k},(_,j)=>(g0+j*g1)%h);groups.push(word);
  for(let e=0;e<L;e++)for(const side of [0,1]){
   let F=[1n,0n],G=[1n,0n],S=new Map(),T=[];
   for(let j=0;j<early.length;j++)for(let r=0;r<2;r++){
    let [p,x,y]=early[j][(side===0?e+r:2*(g%(L/2))+r)%L],sgn=side===0?-1:((e>>(2*j+r))&1?-1:1);
    F=mul(F,[x,BigInt(sgn)*y]);S.set(p,sgn)
   }
   for(let j=0;j<k;j++){let P=terminal[j].slice(t*word[j],t*(word[j]+1));T.push(P.map(x=>x[0]));for(let [p,x,y] of P){let s=side===0?1:-1;G=mul(G,[x,BigInt(s)*y]);S.set(p,s)}}
   const D=mul(F,G),norm=N(D);check(q%norm===0n,"denominator");let z=[q/norm*D[0],-q/norm*D[1]];if(side)z=[-z[1],z[0]];
   (side?B:A).push({g,e,word,F,G,S,T,D,z})
  }
 }
 return {A,B,q,fac,R2,groups,early,terminal};
}
function verify(h,k,L,earlyLo,termLo,t,force=false){
 const {A,B,q,fac,R2,groups,early,terminal}=build(h,k,L,earlyLo,termLo,t);const d=k-1,subsets=choose(Array.from({length:k},(_,i)=>i),d);let minM=null,maxSingle=0n,maxBlock=0n;
 for(const p of terminal.flat().map(x=>x[0]))if(p>maxSingle)maxSingle=p;
 for(const b of B)for(const idx of subsets){let M=prod(idx.flatMap(j=>b.T[j]));if(minM===null||M<minM)minM=M;}
 for(const b of B)for(const T of b.T){const M=prod(T);if(M>maxBlock)maxBlock=M}
 check(minM>4n*R2,"joint modulus height");check(maxSingle<4n*R2,"no single prime height");
 let u=1n,forced=null;
 if(force){const a=A[0],a1=A[1],b=B[h*L],p=2677n,[x,y]=fac.get(p),I=mod(-x*inv(y,p),p),res=z=>mod(z[0]+I*z[1],p);check(b.T[0].includes(p)&&!a.S.has(p),"witness support");check(res(a.D)===res(a1.D)&&res(a.D)!==0n,"repeated single residue");u=mod(I*res(a.D)*inv(res(b.D),p),p);if(u%2n===0n)u+=p;while(gcd(u,q)!==1n)u+=2n*p;forced={p:String(p),I:String(I),u:String(u),F:[a.F.map(String),a1.F.map(String)],pinGroup:a.g,bGroup:b.g}}
 const n=A.length;check(new Set([...A.map(a=>a.z.map(x=>x*u).join(",")),...B.map(b=>b.z.join(","))]).size===2*n,"disjoint");
 let palette=new Set(),G=0n,bad=0,groupBad=0,checks=0,jointTests=0,collisionTests=0,erasureCounts=new Map(),singleCounts=new Map(),maxPin=0,pairCount=0,maxBad=0;
 for(const a of A){
  const hist=new Map(),known=new Map();let pinBad=0;
  for(let bi=0;bi<B.length;bi++){
   const b=B[bi],ax=a.z[0]*u,ay=a.z[1]*u,bx=b.z[0],by=b.z[1],label=(ax-bx)**2n+(ay-by)**2n;
   palette.add(label);G=gcd(G,label);pairCount++;hist.set(label,(hist.get(label)||0)+1);
   let erasedBlocks=[];
   for(let j=0;j<k;j++){
    let erased=true;
    for(const p of b.T[j]){
     if(a.S.has(p)){check(a.S.get(p)!==b.S.get(p)&&label%p!==0n,"shared terminal visible");erased=false;}
     else{const [x,y]=fac.get(p),I=mod(-x*inv(y,p),p),res=z=>mod(z[0]+I*z[1],p);const e=label%(p*p)===0n;check(e===(mod(res(a.D)+I*u*res(b.D),p)===0n),"exact outside erasure");if(!e)erased=false;else{let key=[a.g,bi,String(p)].join(":");singleCounts.set(key,(singleCounts.get(key)||0)+1)}checks++}
    }
    if(erased)erasedBlocks.push(j)
   }
   for(const idx of subsets)if(idx.every(j=>erasedBlocks.includes(j))){const key=[a.g,bi,idx.join(",")].join(":");erasureCounts.set(key,(erasureCounts.get(key)||0)+1);jointTests++}
   const isBad=erasedBlocks.length>=d;if(isBad){bad++;pinBad++}
   // Exact competing group visibility, independent of the coarse block criterion.
   const competitor=groups.some((w,gi)=>gi!==b.g&&w.every((v,j)=>v===b.word[j]||erasedBlocks.includes(j)));
   if(competitor)groupBad++;
   if(known.has(label)){let prev=known.get(label);check(prev.bad&&isBad||prev.g===b.g,"good group decoder");collisionTests++}
   else known.set(label,{bad:isBad,g:b.g})
  }
  maxPin=Math.max(maxPin,...hist.values());maxBad=Math.max(maxBad,pinBad);
 }
 const maxJoint=Math.max(0,...erasureCounts.values()),maxSingleFiber=Math.max(0,...singleCounts.values());check(maxJoint<=1,"joint CRT injectivity");if(force)check(maxSingleFiber>=2,"strict new repeated-single example");
 check(bad<=n*(h*h-1)*subsets.length,"bad budget");check(2*palette.size*n>=n*n-bad,"actual K bound");check([...fac.keys()].every(p=>G%p!==0n),"allocated prime primitive");
 return {h,k,L,t,n,u:String(u),K:palette.size,gcd:String(G),R2:String(R2),minM:String(minM),maxSingle:String(maxSingle),maxBlock:String(maxBlock),maxBlockBelowHeight:maxBlock<4n*R2,bad,groupBad,maxBad,maxJoint,maxSingleFiber,maxPin,pairCount,checks,jointTests,collisionTests,boundNumerator:n-(h*h-1)*subsets.length,boundDenominator:2,forced,early:early.map(P=>P.map(a=>a.map(String))),terminal:terminal.map(P=>P.map(a=>a.map(String)))}
}
const scopes=[
 verify(3,3,8,[100,500],[2677,5000,10000],2,true),
 verify(3,3,12,[100,500],[2677,5000,10000],2,false),
 verify(5,3,8,[100,500],[2677,5000,10000],2,false),
 verify(5,5,8,[100,500],[2677,5000,10000,20000,40000],2,false)
];return {kind:"exact integer research-only",scopes}
}
console.log(JSON.stringify(jointErasureExperiment(),null,2));
