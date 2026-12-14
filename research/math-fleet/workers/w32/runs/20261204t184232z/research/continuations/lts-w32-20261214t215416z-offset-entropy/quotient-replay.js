function quotientReplay(data){
 const N=([x,y])=>x*x-x*y+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u-y*v],conj=([x,y])=>[x-y,-y],mod=(x,p)=>((x%p)+p)%p;
 const factor=p=>{for(let x=-Math.ceil(2*Math.sqrt(p));x<=2*Math.sqrt(p);x++)for(let y=-Math.ceil(2*Math.sqrt(p));y<=2*Math.sqrt(p);y++)if(N([x,y])===p)return [x,y];throw Error("not split")};
 let out=[];
 for(let z of data){let {g,ps,q,A,B}=z,fs=ps.map((p,i)=>i%2?conj(factor(p)):factor(p)).map(a=>a.map(BigInt)),s=0,strict=0,betterCap=0,checks=0,rows=[];
  for(let c of z.cells){let {i,j}=c,fac=fs.filter((_,k)=>Math.floor(k/g)===i||k%g===j).reduce(mul,[1n,0n]),M=N(fac);if(M!==BigInt(c.M))throw Error("M");let bar=conj(fac);
   const cls=a=>mul(a.map(BigInt),bar).map(x=>mod(x,M)).join(",");
   const groups=a=>{let h=new Map;for(let x of a){let k=cls(x);h.set(k,(h.get(k)||0)+1)}return h};
   let a=groups(A[i]),b=groups(B[j]),U=a.size,V=b.size,maxA=Math.max(...a.values()),maxB=Math.max(...b.values()),cap=Math.min(maxA,maxB),lb=V*q+U*q-U*V,old=c.lower,low=Math.max(old,lb,Math.ceil(q*q/cap));
   if(low>c.vectors)throw Error("bound");
   if(cap<c.cap)betterCap++;
   if(low>old)strict++;
   let seen=new Map;for(let x of A[i])for(let y of B[j]){let w=cls([y[0]-x[0],y[1]-x[1]]),pair=cls(x)+"|"+cls(y);if(seen.has(w)&&seen.get(w)!==pair)throw Error("not unique");seen.set(w,pair);checks++}
   if(seen.size!==U*V)throw Error("residue count");
   s+=low;rows.push({i,j,U,V,cap,old,quotientChain:lb,lower:low,actualVectors:c.vectors})
  }
  let newBound=Math.ceil(s/z.env);if(newBound>z.optimized)throw Error("palette");
  out.push({g,q,n:z.n,oldBound:z.kBound,newBound,sumLower:s,strict,betterCap,checks,rows})
 }return out
}
const fs=require('fs');console.log(JSON.stringify(quotientReplay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
