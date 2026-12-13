function main(){
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
 const pools=[[[2,1],[3,2],[6,1],[10,1],[14,1],[16,1]],[[2,1],[10,1],[14,1],[16,1],[20,1],[25,2]]];
 function faces(d){
   const D=1<<d,A=[],B=[];
   for(let k=0;k<3**d;k++){
     let t=k,mask=0,one=0,free=0;
     for(let j=0;j<d;j++){const r=t%3;t=Math.floor(t/3);if(r===2){free++}else{mask|=1<<j;if(r===1)one|=1<<j}}
     const S=Array.from({length:D},(_,s)=>s).filter(s=>(s&mask)===one);
     (free%2?B:A).push(S);
   }
   A.shift();return [A,B];
 }
 function cube(d){const D=1<<d,A=[],B=[];for(let k=0;k<2**D;k++){const S=Array.from({length:D},(_,s)=>s).filter(s=>k&(1<<s));(pop(k)%2?B:A).push(S)}return [A,B]}
 function test(d,kind,pool){
   const [A,B]=kind==="face"?faces(d):cube(d),D=1<<d, pi=pools[pool].slice(0,d);
   const re=Array.from({length:D},(_,s)=>Array.from({length:D},(_,t)=>{
     let z=[1n,0n];for(let j=0;j<d;j++)if((s^t)&(1<<j)){let [a,b]=pi[j];z=mul(z,[BigInt(a),BigInt(s&(1<<j)?b:-b)])}return z[0];
   }));
   const powers=Array.from({length:d},(_,j)=>3**j);
   const idx=Array.from({length:D},(_,s)=>Array.from({length:D},(_,t)=>powers.reduce((v,w,j)=>v+w*((s>>j&1)-(t>>j&1)+1),0)));
   const reverse=3**d-1;
   const actual=new Set(),formal=new Set(),control=new Set(),cross=new Map(),back=B.map(()=>new Map());
   let maxA=0,maxB=0,largeA=0,largeB=0,pinnedA=0,pinnedB=0;
   for(let ai=0;ai<A.length;ai++){
     const a=A[ai],pin=new Map();
     for(let bi=0;bi<B.length;bi++){
       const b=B[bi],v=Array(D).fill(0);for(const s of a)v[s]++;for(const s of b)v[s]--;
       const active=v.map((x,i)=>x?i:-1).filter(x=>x>=0);
       if(!active.length)throw Error("overlap");
       const L=Array(D).fill(0n),P=new Map();L[0]=BigInt(active.length);P.set(reverse/2,active.length);
       for(let j=0;j<active.length;j++)for(let k=j+1;k<active.length;k++){
         const s=active[j],t=active[k],h=v[s]*v[t],m=idx[s][t],n=reverse-m;
         L[s^t]+=BigInt(2*h)*re[s][t];
         P.set(m,(P.get(m)||0)+h);P.set(n,(P.get(n)||0)+h);
       }
       const l=L.map(String).join(","),p=[...P.entries()].filter(x=>x[1]).sort((x,y)=>x[0]-y[0]).map(x=>x.join(":")).join(",");
       const c=active.length===1?"unit":active.map(s=>`${s}:${v[s]*v[active[0]]}`).join(",");
       actual.add(l);formal.add(p);control.add(c);
       const old=cross.get(p);if(old!==undefined&&old!==l)throw Error("formal equality failed");cross.set(p,l);
       pin.set(l,(pin.get(l)||0)+1);const q=back[bi];q.set(l,(q.get(l)||0)+1)
     }
     let m=Math.max(...pin.values());maxA=Math.max(maxA,m);if(m>=3)largeA++;pinnedA+=pin.size;
   }
   for(const q of back){let m=Math.max(...q.values());maxB=Math.max(maxB,m);if(m>=3)largeB++;pinnedB+=q.size}
   return {d,kind,pool,primes:pi.map(([a,b])=>a*a+b*b),n:A.length,edges:A.length*B.length,K:actual.size,formal:formal.size,control:control.size,maxA,maxB,largeA,largeB,pinnedA,pinnedB};
 }
 const out=[];
 for(let d=1;d<=3;d++)for(let pool=0;pool<2;pool++)out.push(test(d,"cube",pool));
 for(let d=2;d<=5;d++)for(let pool=0;pool<2;pool++)out.push(test(d,"face",pool));
 return out;
}
console.log(JSON.stringify(main(),null,2));
