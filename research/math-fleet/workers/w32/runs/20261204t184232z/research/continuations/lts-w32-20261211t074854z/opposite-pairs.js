function oppositePairs(){
 const mod=(a,p)=>(a%p+p)%p, abs=a=>a<0n?-a:a;
 const add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b], scale=([a,b],k)=>[a*k,b*k], norm=([a,b])=>a*a+b*b;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 const inverse=(a,p)=>{let [x,y,u,v]=[mod(a,p),p,1n,0n];while(y){const k=x/y;[x,y,u,v]=[y,x-k*y,v,u-k*v]}if(x!==1n)throw Error("nonunit");return mod(u,p)};
 const evalp=([a,b],t,p)=>mod(a+b*t,p),key=z=>z.join(",");
 const root=(z,p)=>mod(-z[0]*inverse(z[1],p),p);
 const lift=(z,p)=>{const t=root(z,p);return mod(t-p*((t*t+1n)/p)*inverse(2n*t,p),p*p)};
 const nearest=(a,n)=>a>=0n?(a+n/2n)/n:-((-a+n/2n)/n);
 const reduce=(z,v)=>{const n=norm(v),w=mul(z,conj(v));return sub(z,mul(v,w.map(a=>nearest(a,n))))};
 const configs=[
 {R:[[15n,28n]],S:[[3n,100n]],T:[5n,6n],s:2},
 {R:[[15n,28n]],S:[[3n,100n]],T:[5n,6n],s:8},
 {R:[[15n,28n]],S:[[3n,100n]],T:[31400n,3747n],s:8},
 {R:[[1n,10n],[3n,10n]],S:[[15n,28n],[3n,100n]],T:[5n,6n],s:4},
 {R:[[1n,10n],[3n,10n]],S:[[15n,28n],[3n,100n]],T:[31400n,3747n],s:8}
 ];
 const output=[];
 for(const {R,S,T,s} of configs){
   const fs=[...R,...S,T],primes=fs.map(norm),r=fs.length,bit=1<<(r-1),m=2**r,n=2*s*m,Q=primes.reduce((a,b)=>a*b,1n),pT=norm(T),Q0=Q/pT,H=Q0*pT*pT;
   const A=[],B=[],groups=[],seenB=new Set();let trials=0;
   for(let g=0;g<m;g++){
     const type=(g&bit)?1:0,h=g^bit,chosen=fs.map((f,j)=>((g>>j)&1)?conj(f):f),inside=chosen.map((_,j)=>type===0?j<R.length:j>=R.length&&j<r-1);
     let U=[1n,0n],W=[1n,0n],q=1n;
     for(let j=0;j<r-1;j++)if(inside[j]){U=mul(U,chosen[j]);q*=primes[j]}else W=mul(W,mul(chosen[j],chosen[j]));
     const v=mul(U,W),piB=chosen.at(-1),piA=conj(piB),Bsq=mul(piB,piB),Asq=mul(piA,piA),I=mul(U,Asq);
     const den=mul(conj(U),Bsq),modulus=q*pT*pT;
     let crt=0n;
     for(let j=0;j<r-1;j++)if(inside[j]){
       const p=primes[j],t=root(chosen[j],p),rhs=mod(-t*inverse(evalp(den,t,p),p),p),M=modulus/p;
       crt=mod(crt+rhs*M*inverse(M,p),modulus);
     }
     const t2=lift(piA,pT),p2=pT*pT,rhs=mod(-t2*evalp(U,t2,p2)*inverse(q*evalp(Bsq,t2,p2),p2),p2);
     crt=mod(crt+rhs*q*inverse(q,p2),modulus);
     const w=reduce([crt,0n],I);
     let found=false;
     for(let ell=0;ell<100000&&!found;ell++){
       trials++;const w0=add(w,scale(I,BigInt(ell))),C=scale(mul(mul(W,Bsq),w0),q);
       const aa=[],bb=[];
       for(let k=0;k<2*s;k++)aa.push(add(C,scale([-v[1],v[0]],1n+H*BigInt(k))));
       for(let j=1;j<=s;j++){bb.push(add(C,scale(v,H*BigInt(j))));bb.push(sub(C,scale(v,H*BigInt(j))))}
       if(bb.some(z=>seenB.has(key(z))))continue;
       let ok=true;
       for(let j=0;j<r&&ok;j++){
         const p=primes[j],tB=root(chosen[j],p),tA=j===r-1?mod(-tB,p):tB,tB2=lift(chosen[j],p),tA2=j===r-1?mod(-tB2,p*p):tB2;
         if(aa.some(a=>evalp(a,tA2,p*p)!==0n||evalp(a,mod(-tA,p),p)===0n))ok=false;
         if(!inside[j]&&bb.some(z=>evalp(z,tB2,p*p)!==0n||evalp(z,mod(-tB,p),p)===0n))ok=false;
         if(inside[j]&&bb.some(z=>z.some(x=>x%q!==0n)||evalp(z.map(x=>x/q),tB,p)===0n))ok=false;
       }
       if(!ok)continue;
       for(const z of bb)seenB.add(key(z));
       A.push(...aa.map(z=>({z,h,type,g})));B.push(...bb.map(z=>({z,g,type})));
       groups.push({g,h,type,q:String(q),ell,C:C.map(String),v:v.map(String)});found=true;
     }
     if(!found)throw Error("lift exhausted");
   }
   if(new Set([...A,...B].map(a=>key(a.z))).size!==2*n)throw Error("disjointness");
   let maxRadius2=0n;for(const {z} of [...A,...B])if(norm(z)>maxRadius2)maxRadius2=norm(z);
   const all=new Set(),local=[new Set(),new Set()];
   let gAll=0n,minPinned=n,maxPinned=0,maxOpp=0,minOpp=n,checks=0,witnesses=0,oppCollisionPins=0,maxMult=0;
   for(let i=0;i<n;i++){
     const a=A[i],pin=new Map(),opp=new Set();
     for(const bb of B){
       const d=norm(sub(a.z,bb.z));all.add(d);pin.set(d,(pin.get(d)||0)+1);if(gAll!==1n)gAll=gcd(gAll,d);
       if(((a.h^bb.g)&bit)!==0)opp.add(d);
       if(a.g===bb.g)local[a.type].add(d);
       for(let j=0;j<r;j++){
         const inQ=bb.type===0?j<R.length:j>=R.length&&j<r-1,same=((a.h>>j)&1)===((bb.g>>j)&1),p=primes[j];
         if((d%p===0n)!==(inQ||same))throw Error("support");
         if(inQ&&same&&d%(p*p)===0n)throw Error("valuation one");
         if(!inQ&&same&&d%(p*p)!==0n)throw Error("valuation two");
         checks++;
       }
     }
     minPinned=Math.min(minPinned,pin.size);maxPinned=Math.max(maxPinned,pin.size);
     minOpp=Math.min(minOpp,opp.size);maxOpp=Math.max(maxOpp,opp.size);if(opp.size<n/2)oppCollisionPins++;
     for(const c of pin.values())maxMult=Math.max(maxMult,c);
     for(let j=0;j<s;j++){
       const bb1=B[a.g*2*s+2*j],bb2=B[a.g*2*s+2*j+1];
       if(norm(sub(a.z,bb1.z))!==norm(sub(a.z,bb2.z)))throw Error("paired witness");
       if(((a.h^bb1.g)&bit)===0)throw Error("not opposite");
       witnesses++;
     }
   }
   if(maxOpp>n/2-s||maxPinned>n-s||oppCollisionPins!==n)throw Error("lost witnesses");
   output.push({s,n,primes:primes.map(String),rCount:R.length,Q:String(Q),H:String(H),rawGcd:String(gAll),maxRadius2:String(maxRadius2),subperiod:maxRadius2<Q**4n,rawRadiusRatio:Math.sqrt(Number(maxRadius2))/Number(Q*Q),palette:all.size,localPalettes:local.map(x=>x.size),minPinned,maxPinned,minOpp,maxOpp,oppCollisionPins,maxMult,checks,witnesses,trials,groups});
 }
 return output;
}
console.log(JSON.stringify(oppositePairs(),null,2));
