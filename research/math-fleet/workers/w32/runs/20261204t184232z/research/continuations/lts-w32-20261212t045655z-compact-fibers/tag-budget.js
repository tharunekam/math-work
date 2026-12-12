const experiment = function experiment(){
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const mod=(a,m)=>(a%m+m)%m,prod=xs=>xs.reduce((a,b)=>a*b,1n);
 const assert=x=>{if(!x)throw Error("failed assertion")};
 const add=(m,k,v=1)=>m.set(k,(m.get(k)||0)+v);
 const norm=(a,b)=>(a.x-b.x)**2n+(a.y-b.y)**2n;
 function config(G,rank,control){
   const P=G.map(g=>g.map(BigInt)),ps=P.flat(),T=prod(ps),H=2**P.length,m=2**rank,J=m/2;
   const M=prod(P.flatMap((g,i)=>i<rank?g:[g[0]])),Rmin=prod(P.map(g=>g[0]<g[1]?g[0]:g[1]));
   const AA=[],BB=[];
   for(let t=0;t<H;t++)for(let side=0;side<2;side++){
      let r=0n;for(let i=0;i<ps.length;i++){let p=ps[i],w=T/p,inv=1n;while(mod(w*inv,p)!==1n)inv++;let bit=((t>>(i>>1))&1)^(side&&(i%2));r+=BigInt(bit)*w*inv}
      (side?BB:AA).push(mod(r,T));
   }
   const A=[],B=[],targets=[];
   const eligible=(a,b)=>M%(T/gcd(b-a,T))===0n;
   for(let t=0;t<H;t++){
     const a=AA[t],b=BB[t];
     let count=0;
     for(let k=0;k<H;k++)if(eligible(a,BB[k])){
       const y=1n+(BB[k]-a)*M/T+(control?1n:0n);
       assert((BB[k]-a)*M%T===0n); A.push({x:a+T*M,y:T*y,t,r:a,ix:M,iy:y,anchor:k});count++;
     }
     assert(count===m);
     for(let j=1;j<=J;j++){
       const jj=BigInt(j),i=B.length;
       for(const sig of [-1n,1n]){
         const x=M+sig*jj*M,y=1n+sig*jj;B.push({x:b+T*x,y:T*y,t,r:b,ix:x,iy:y});
       }targets.push([i,i+1]);
     }
   }
   const n=H*m;assert(A.length===n&&B.length===n&&new Set(A.concat(B).map(a=>`${a.x},${a.y}`)).size===2*n);
   let all=new Map(),pinNonvertical=0,maxPin=0,minPin=n,common=0n,selected=0,maxTags=0;
   for(const a of A){
     const F=new Map(),J=new Map();
     for(const b of B){
        const N=norm(a,b),D=gcd(b.r-a.r,T);assert(gcd(N,T)===D&&N%(D*D)===0n);
        add(all,N);add(F,N);add(J,`${N},${b.x}`);common=gcd(common,N);
     }
     minPin=Math.min(minPin,F.size);for(const k of F.values()){maxPin=Math.max(maxPin,k);pinNonvertical+=k*(k-1)/2}for(const k of J.values())pinNonvertical-=k*(k-1)/2;
   }
   for(const [i,j] of targets){
      let tags=new Set(),cnt=0;for(const a of A)if(norm(a,B[i])===norm(a,B[j])){assert(eligible(a.r,B[i].r));tags.add(a.t);cnt++}
      if(!control)assert(cnt===m&&tags.size===m);selected+=cnt;maxTags=Math.max(maxTags,tags.size);
   }
   const width=arr=>{let m=0n;for(let t=0;t<H;t++){
      const s=arr.filter(x=>x.t===t);for(const dim of ["ix","iy"]){let a=s[0][dim],b=a;for(const x of s){if(x[dim]<a)a=x[dim];if(x[dim]>b)b=x[dim]}if(b-a>m)m=b-a}
    }return m};
   const NA=width(A),NB=width(B);
   let cap=0n,eligiblePairCount=0;
   for(let i=0;i<B.length;i++)for(let j=i+1;j<B.length;j++){
      const a=B[i],b=B[j];if(a.t!==b.t||a.ix===b.ix)continue;
      const dx=b.ix-a.ix,dy=b.iy-a.iy,g=gcd(dx,dy),u=abs(dx/g),v=abs(dy/g),L=u>v?u:v;
      const h=AA.filter(r=>u%(T/gcd(a.r-r,T))===0n).length;
      assert(BigInt(h)*Rmin<=u);cap+=BigInt(h)*(1n+NA/L);eligiblePairCount+=h;
   }
   assert(BigInt(pinNonvertical)<=cap);
   assert(cap*Rmin<=BigInt(H*m*(m-1)/2)*(NA+NB));
   return {G,rank,control,n,K:all.size,edges:n*n,minPin,maxPin,selected,maxTags,pinNonvertical,cap:String(cap),eligiblePairCount,Rmin:String(Rmin),T:String(T),M:String(M),NA:String(NA),NB:String(NB),primitive:common===1n}
 }
 let out=[];
 for(const G of [[[5,13],[17,29]],[[5,13],[101,109],[1009,1013]],[[5,13],[17,29],[101,109],[1009,1013]],[[5,13],[101,109],[1009,1013],[1000033,1000037]]])
 for(let rank=1;rank<=G.length;rank++)for(const control of [false,true])out.push(config(G,rank,control));
 return out;
};
console.log(JSON.stringify(experiment(),null,2));
