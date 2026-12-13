function experiment(){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, sub=([a,b],[c,d])=>[a-c,b-d], conj=([a,b])=>[a,-b], key=z=>z.join(",");
 const exact=(p)=>{for(let x=1;x*x<p;x++){let y=Math.floor(Math.sqrt(p-x*x));if(x*x+y*y===p)return [BigInt(x),BigInt(y)]}throw Error("not split")};
 const pop=x=>{let n=0;while(x){n+=x&1;x>>=1}return n};
 const cases=[[[5,13,17],9,12],[[5,13,101,109],25,16],[[13,17,1009,1013],100,24],[[5,13,101,109,1009,1013],400,16]];
 const out=[];
 for(const [ps,r,m] of cases){
   const P=ps.reduce((a,b)=>a*BigInt(b),1n),s=ps.length,H=1<<(s-1);
   // Deterministic sparse multiplier sample; deliberately use large radii
   // and permit all coprime multiplier norms, not just one radius.
   let candidates=[];for(let x=1;x<=r;x++)for(let y=0;y<=r;y++){
     let z=[BigInt(x),BigInt(y)],t=norm(z);
     if(t<=BigInt(r*r)&&t>=BigInt(Math.floor(r*r/4))&&gcd(t,P)===1n)candidates.push(z);
   }
   candidates.sort((a,b)=>{const v=norm(a)-norm(b);return v<0n?-1:v>0n?1:0});
   if(candidates.length<m)throw Error("short candidate pool");
   const U=Array.from({length:m},(_,i)=>candidates[Math.floor(i*(candidates.length-1)/(m-1))]);
   const factors=ps.map(exact),words=Array.from({length:2*H},(_,w)=>factors.reduce((a,z,k)=>mul(a,(w>>k)&1?conj(z):z),[1n,0n]));
   const partition=(type,w)=>type==="parity"?pop(w)%2:type==="split-largest"?(w>>(s-1))&1:(w&1);
   for(const type of ["parity","split-largest","split-smallest"]){
     let A=[],B=[];for(let w=0;w<2*H;w++){let dest=partition(type,w)?B:A;for(let u=0;u<m;u++)dest.push({w,u,z:mul(words[w],U[u])})}
     if(A.length!==H*m||B.length!==H*m||new Set([...A,...B].map(a=>key(a.z))).size!==2*H*m)throw Error("cardinality");
     let palette=new Set(),gcdLabels=0n,gcdCoords=0n,maxPin=0,maxPinB=0,radialConflicts=0,actualVectorCollisionPairs=0,maxD=0n,maxDClassK=0,maxDClassVectors=0,maxDClassMultiplicity=0,quotientChecks=0,certifiedClassBound=0;
     let byB=B.map(()=>new Map()),globalRadial=new Map(),groups=new Map();
     const all=[...A,...B];let radius2=0n;for(let a of all){if(norm(a.z)>radius2)radius2=norm(a.z);gcdCoords=gcd(gcdCoords,gcd(...a.z))}
     for(let a of A){
       const pin=new Map();for(let j=0;j<B.length;j++){
         const b=B[j],v=sub(a.z,b.z),L=norm(v),lk=L.toString(),expanded=norm(a.z)+norm(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);
         if(L!==expanded||L===0n)throw Error("bad label");palette.add(lk);gcdLabels=gcd(gcdLabels,L);
         pin.set(lk,(pin.get(lk)||0)+1);byB[j].set(lk,(byB[j].get(lk)||0)+1);
         const radial=norm(U[a.u])+":"+norm(U[b.u]);if(globalRadial.has(lk)&&globalRadial.get(lk)!==radial)radialConflicts++;else globalRadial.set(lk,radial);
         const pair=a.w+":"+b.w;let group=groups.get(pair);if(!group){
           let D=1n;for(let k=0;k<s;k++)if(((a.w^b.w)>>k)&1)D*=BigInt(ps[k]);
           group={D,labels:new Map(),vectors:new Map()};groups.set(pair,group)
         }
         const D=group.D,common=P/D;if(L%common!==0n||L/common>4n*BigInt(r*r)*D)throw Error("quotient");quotientChecks++;
         const vk=key(v);let set=group.labels.get(lk);if(!set){set=new Set();group.labels.set(lk,set)}set.add(vk);group.vectors.set(vk,(group.vectors.get(vk)||0)+1)
       }
       for(const k of pin.values())maxPin=Math.max(maxPin,k)
     }
     for(const p of byB)for(const k of p.values())maxPinB=Math.max(maxPinB,k);
     for(const group of groups.values()){
       const D=group.D;
       // Packing bound, computed without floating point.
       let c=0;while(BigInt((c+1)*(c+1))*D<=4n*BigInt(r*r))c++;
       const bound=(c+1)*(c+1);
       let mult=0,rep=0;for(const z of group.vectors.values()){if(z>bound)throw Error("packing");mult=Math.max(mult,z);actualVectorCollisionPairs+=z*(z-1)/2}
       for(const z of group.labels.values())rep=Math.max(rep,z.size);
       const lb=Math.ceil(m*m/(bound*rep));if(group.labels.size<lb)throw Error("actual rep bound");certifiedClassBound=Math.max(certifiedClassBound,lb);
       if(D>maxD){maxD=D;maxDClassK=group.labels.size;maxDClassVectors=group.vectors.size;maxDClassMultiplicity=mult}
     }
     out.push({ps,r,m,n:A.length,type,P:String(P),K:palette.size,mixedEdges:A.length*B.length,radialConflicts,maxPin,maxPinB,gcdLabels:String(gcdLabels),gcdCoords:String(gcdCoords),radius2:String(radius2),subperiod:radius2<P*P,actualVectorCollisionPairs,maxD:String(maxD),maxDClassK,maxDClassVectors,maxDClassMultiplicity,quotientChecks,certifiedClassBound})
   }
 }
 return out;
}
console.log(JSON.stringify(experiment(), null, 2));
