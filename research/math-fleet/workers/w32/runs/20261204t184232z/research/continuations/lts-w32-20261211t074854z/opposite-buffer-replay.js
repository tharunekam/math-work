function audit(input){
 const result=[];
 for(const rec of input){
   const {L,n,b}=rec,primes=rec.primes.map(BigInt),T=primes.at(-1),A=[],B=[];
   for(const g of rec.groups){const q=BigInt(g.q),D=BigInt(g.D),[x,y]=g.V.map(BigInt),a=g.a0.map(BigInt),bb=g.b0.map(BigInt);for(let j=0;j<L;j++)for(let k=0;k<L;k++){const u=2n*q*q*D*BigInt(j),v=2n*q*D*BigInt(k);A.push({z:[a[0]+x*u-y*v,a[1]+y*u+x*v],h:g.h,type:g.type});B.push({z:[bb[0]+x*u-y*v,bb[1]+y*u+x*v],h:g.h,type:g.type})}}
   let minOpp=n,maxOpp=0,pinChecks=0,pairChecks=0,triChecks=0, minSupportBound=n;
   const N=z=>z[0]*z[0]+z[1]*z[1], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
   if(4n*BigInt(rec.maxRadius2)>=T**4n)throw Error("diameter exceeds buffer squared");
   for(const a of A){
     const opp=new Set(),bySupport=new Map();
     for(const v of B){
       const d=N(sub(a.z,v.z));
       if(a.type!==v.type){opp.add(d);pinChecks++}
       let M=1n,q=1n;for(let p=0;p<primes.length;p++){if(p>=v.type*b&&p<(v.type+1)*b)q*=primes[p];else if(((a.h>>p)&1)!==((v.h>>p)&1))M*=primes[p]}
       const id=v.type+":"+M.toString()+":"+d.toString();
       if(!bySupport.has(id))bySupport.set(id,{M,q,points:[]});
       bySupport.get(id).points.push(v.z);
     }
     if(opp.size!==n/2)throw Error("buffer injection");
     minOpp=Math.min(minOpp,opp.size);maxOpp=Math.max(maxOpp,opp.size);
     const count=[0,0];
     for(const {M,q,points} of bySupport.values()){
       for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++){
         const d=sub(points[j],points[i]);if(d.some(x=>x%(q*M*M)!==0n)||N(d)%(q**3n*M**4n)!==0n)throw Error("pair lattice condition");pairChecks++;
         for(let k=j+1;k<points.length;k++){const e=sub(points[k],points[i]),det=d[0]*e[1]-d[1]*e[0];if(!det||det%(q**4n*M**6n)!==0n)throw Error("area condition");triChecks++}
       }
     }
     for(const id of bySupport.keys())count[Number(id[0])]++;
     minSupportBound=Math.min(minSupportBound,Math.max(...count));
   }
   result.push({n,minOpp,maxOpp,pinChecks,pairChecks,triChecks,minSupportBound})
 }
 return result;
}
console.log(JSON.stringify(audit(require('./partial-moduli.json')),null,2));
