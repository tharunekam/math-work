// Run with node comparable-block-replay.js comparable-block-experiment.json
const d=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify((function replay(data){
 const gcd=(a,b)=>{while(b){let r=a%b;a=b;b=r}return a};
 const q=data.blocks.flat().reduce((s,p)=>s*BigInt(p),1n);
 const opts=data.blocks.map(B=>B.flatMap(p=>{
   let x=1;while(!Number.isInteger(Math.sqrt(p-x*x)))x+=2;
   const y=Math.sqrt(p-x*x);
   return [{p:BigInt(p),x:BigInt(x),y:BigInt(y)},{p:BigInt(p),x:BigInt(x),y:-BigInt(y)}]
 }));
 let words=[[]];for(const o of opts)words=words.flatMap(w=>o.map((f,i)=>[...w,{...f,tag:i}]));
 const pts=words.map(w=>{
   const D=w.reduce((s,f)=>s*f.p,1n);
   // Coefficient convolution of the two Gaussian factors, then multiply by q/D.
   let c=[1n];for(const f of w){let r=Array(c.length+1).fill(0n);for(let i=0;i<c.length;i++){r[i]+=f.x*c[i];r[i+1]+=f.y*c[i]}c=r}
   let x=0n,y=0n;for(let i=0;i<c.length;i++){if(i%4===0)x+=c[i];if(i%4===1)y+=c[i];if(i%4===2)x-=c[i];if(i%4===3)y-=c[i]}
   return {x:x*q/D,y:y*q/D,N:q*q/D,S:w.map(f=>f.p),tag:w.map(f=>f.tag)};
 });
 const out=[];
 for(const [i,e] of data.scopes.entries()){
   const cap=i===2?3:4,u=BigInt(e.u);
   const A=pts.filter((_,idx)=>idx%4<cap),B=pts.filter((_,idx)=>(idx+1)%4<cap),n=A.length;
   const H=A[0].tag.length,counts=Array.from({length:H},()=>new Map());
   for(const a of A)for(let j=0;j<H;j++){let k=a.tag.filter((_,i)=>i!==j).join(",");counts[j].set(k,(counts[j].get(k)||0)+1)}
   const fiberCaps=counts.map(m=>[...m.values()].reduce((s,x)=>s+Math.min(9,x),0));
   const P=new Map(),bad=Array(n).fill(0);let G=0n,E=0,C=0,checks=0;
   for(const b of B)for(const [j,a] of A.entries()){
     const d=u*u*a.N+b.N-2n*u*(-a.x*b.y+a.y*b.x);
     if(d<=0n)throw Error("positive");
     P.set(d,(P.get(d)||0)+1);G=gcd(G,d);
     let erased=0;
     for(let k=0;k<H;k++)if(a.S[k]!==b.S[k]){
       checks++;if(d%(b.S[k]*b.S[k])===0n)erased++;
     }
     if(erased){E++;C+=erased;bad[j]++}
   }
   const got={u:e.u,n,K:P.size,rawGcd:String(G),badEdges:E,erasures:C,checks,largestGoodPin:n-Math.min(...bad),pairs:[...P.values()].reduce((s,v)=>s+v,0)};
   for(const [k,v] of Object.entries(got))if(e[k]!==v)throw Error("mismatch "+k+" "+v+" "+e[k]);
   const bound=Math.max(0,(n-fiberCaps.reduce((a,b)=>a+b,0))/2);
   if(P.size<bound||C>n*fiberCaps.reduce((a,b)=>a+b,0))throw Error("fiber cap theorem");
   out.push({...got,occupiedOutsideFibers:counts.map(m=>m.size),fiberCaps,refinedTheoremLower:bound});
 }
 return out;
})(d),null,2));
