function tensorReview(){
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
 const pools=[[[2,1],[3,2],[6,1],[10,1],[14,1]],[[2,1],[10,1],[14,1],[16,1],[20,1]]];
 function cases(d,signed,pool){
   const D=1<<d,alphabet=signed?[[1,0],[0,1],[1,1],[1,-1]]:[[1,0],[0,1],[1,1]],q=alphabet.length,pi=pools[pool].slice(0,d);
   const pts=[];
   for(let k=0;k<q**d;k++){
     let m=k,fs=[];for(let j=0;j<d;j++){fs.push(alphabet[m%q]);m=Math.floor(m/q)}
     const free=fs.filter(([a,b])=>a&&b).length;
     const v=Array.from({length:D},(_,s)=>fs.reduce((x,f,j)=>x*f[(s>>j)&1],1));
     pts.push({free,v});
   }
   const A=pts.filter(x=>x.free%2===0),B=pts.filter(x=>x.free%2===1);if(!signed)A.shift();
   const re=Array.from({length:D},(_,s)=>Array.from({length:D},(_,t)=>{let z=[1n,0n];for(let j=0;j<d;j++)if((s^t)&(1<<j)){const [a,b]=pi[j];z=mul(z,[BigInt(a),BigInt(s&(1<<j)?b:-b)])}return z[0]}));
   const pow=Array.from({length:d},(_,j)=>3**j),idx=Array.from({length:D},(_,s)=>Array.from({length:D},(_,t)=>pow.reduce((v,w,j)=>v+w*((s>>j&1)-(t>>j&1)+1),0))),rev=3**d-1;
   function key(a,b){
     const v=a.v.map((x,i)=>x-b.v[i]),active=v.map((x,i)=>x?i:-1).filter(x=>x>=0);
     if(!active.length)throw Error("equal");
     const L=Array(D).fill(0n),P=new Map(),C=[];let trace=0;
     for(const s of active)trace+=v[s]*v[s];
     L[0]=BigInt(trace);P.set(rev/2,trace);
     for(let j=0;j<active.length;j++)for(let k=j+1;k<active.length;k++){const s=active[j],t=active[k],h=v[s]*v[t],m=idx[s][t],n=rev-m;L[s^t]+=BigInt(2*h)*re[s][t];P.set(m,(P.get(m)||0)+h);P.set(n,(P.get(n)||0)+h);C.push(`${s},${t}:${h}`)}
     return [L.map(String).join(","),[...P.entries()].filter(x=>x[1]).sort((x,y)=>x[0]-y[0]).map(x=>x.join(":")).join(","),`${trace};${C.join(",")}`];
   }
   const actual=new Set(),formal=new Set(),control=new Set(),back=B.map(()=>new Map());let maxA=0,maxB=0,largeA=0,largeB=0,pinnedA=0,pinnedB=0;
   for(const a of A){const m=new Map();for(let j=0;j<B.length;j++){const [l,h,c]=key(a,B[j]);actual.add(l);formal.add(h);control.add(c);m.set(l,(m.get(l)||0)+1);back[j].set(l,(back[j].get(l)||0)+1)}const t=Math.max(...m.values());maxA=Math.max(maxA,t);largeA+=+(t>=3);pinnedA+=m.size}
   for(const m of back){const t=Math.max(...m.values());maxB=Math.max(maxB,t);largeB+=+(t>=3);pinnedB+=m.size}
   let maxFormal=0,maxActual=0,pinEdges=0;
   for(const a of pts){const mf=new Map(),ma=new Map();for(const b of pts){if(a===b||b.free>a.free)continue;const [l,h]=key(a,b);mf.set(h,(mf.get(h)||0)+1);ma.set(l,(ma.get(l)||0)+1);pinEdges++}
     if(mf.size)maxFormal=Math.max(maxFormal,...mf.values());
     if(ma.size)maxActual=Math.max(maxActual,...ma.values());
   }
   if(maxFormal>(signed?4:2))throw Error("maximal pin theorem failed");
   return {d,kind:signed?"signed":"face",pool,primes:pi.map(([a,b])=>a*a+b*b),n:A.length,edges:A.length*B.length,K:actual.size,formal:formal.size,control:control.size,maxA,maxB,largeA,largeB,pinnedA,pinnedB,pinEdges,maxFormal,maxActual};
 }
 const out=[];for(let d=2;d<=4;d++)for(let p=0;p<2;p++)out.push(cases(d,true,p));
 for(let d=2;d<=5;d++)for(let p=0;p<2;p++)out.push(cases(d,false,p));
 return out;
}
console.log(JSON.stringify(tensorReview(),null,2));
