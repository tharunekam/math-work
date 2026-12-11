function replay(input){
 const nrm=([a,b])=>a*a+b*b,dot=([a,b],[c,d])=>a*c+b*d,sub=([a,b],[c,d])=>[a-c,b-d],gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const results=[];
 for(const rec of input){
   const {n,s,rCount}=rec,H=BigInt(rec.H),primes=rec.primes.map(BigInt),bit=1<<(primes.length-1),T=primes.at(-1),A=[],B=[];
   for(const {C,v,g,h,type,q} of rec.groups){
     const [x,y]=C.map(BigInt),[u,w]=v.map(BigInt),qq=BigInt(q);
     if(nrm([u,w])*qq!==(BigInt(rec.Q)/T)**2n)throw Error("direction norm");
     for(let k=0;k<2*s;k++){const f=1n+H*BigInt(k);A.push({z:[x-w*f,y+u*f],g,h,type})}
     for(let j=1;j<=s;j++)for(const sign of [1n,-1n]){const f=sign*H*BigInt(j);B.push({z:[x+u*f,y+w*f],g,type})}
   }
   if(new Set([...A,...B].map(x=>x.z.join(","))).size!==2*n)throw Error("disjoint");
   const A2=A.map(x=>nrm(x.z)),B2=B.map(x=>nrm(x.z));
   let maxR=0n,g=0n,checks=0,actualOppPairs=0,designated=0,leastPin=n,mostPin=0,leastOpp=n,mostOpp=0,maxMult=0;
   for(const r of [...A2,...B2])if(r>maxR)maxR=r;
   const all=new Set(),local=[new Set(),new Set()];
   for(let i=0;i<n;i++){
     const a=A[i],pin=new Map(),opp=new Map();
     for(let j=0;j<n;j++){
       const b=B[j],d=A2[i]+B2[j]-2n*dot(a.z,b.z);if(d<=0n)throw Error("zero");
       all.add(d);if(g!==1n)g=gcd(g,d);pin.set(d,(pin.get(d)||0)+1);
       if(((a.h^b.g)&bit)!==0){if(!opp.has(d))opp.set(d,[]);opp.get(d).push(j)}
       if(a.g===b.g)local[a.type].add(d);
       for(let k=0;k<primes.length;k++){
         const p=primes[k],inside=b.type===0?k<rCount:k>=rCount&&k<primes.length-1,same=((a.h>>k)&1)===((b.g>>k)&1);
         if((d%p===0n)!==(inside||same))throw Error("support");
         if(inside&&same&&d%(p*p)===0n)throw Error("exact one");
         if(!inside&&same&&d%(p*p)!==0n)throw Error("at least two");
         checks++;
       }
     }
     leastPin=Math.min(leastPin,pin.size);mostPin=Math.max(mostPin,pin.size);leastOpp=Math.min(leastOpp,opp.size);mostOpp=Math.max(mostOpp,opp.size);
     for(const k of pin.values())maxMult=Math.max(maxMult,k);
     for(const js of opp.values())for(let l=0;l<js.length;l++)for(let m=l+1;m<js.length;m++){const d=sub(B[js[l]].z,B[js[m]].z);if(d.some(x=>x%(T*T)!==0n))throw Error("opposite pair divisibility");actualOppPairs++}
     for(let j=0;j<s;j++){const t=a.g*2*s+2*j,b0=B[t],b1=B[t+1],d0=A2[i]+B2[t]-2n*dot(a.z,b0.z),d1=A2[i]+B2[t+1]-2n*dot(a.z,b1.z);if(d0!==d1)throw Error("witness");designated++}
   }
   if(all.size!==rec.palette||g!==BigInt(rec.rawGcd)||maxR!==BigInt(rec.maxRadius2)||leastPin!==rec.minPinned||mostPin!==rec.maxPinned||leastOpp!==rec.minOpp||mostOpp!==rec.maxOpp||maxMult!==rec.maxMult||local.some((x,i)=>x.size!==rec.localPalettes[i]))throw Error("summary");
   results.push({n,completePairs:n*n,checks,actualOppPairs,designated,palette:all.size,minPinned:leastPin,maxPinned:mostPin,maxMult});
 }
 return results;
}
console.log(JSON.stringify(replay(require('./opposite-pairs.json')),null,2));
