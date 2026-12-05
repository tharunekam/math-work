function experiment(){
const mod=(a,p)=>(a%p+p)%p, add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, conj=([a,b])=>[a,-b], gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a}, round=(a,b)=>a>=0n?(a+b/2n)/b:-((-a+b/2n)/b);
const inv=(a,p)=>{a=mod(a,p);let b=p,x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inv");return mod(x,p)};
const factor=p=>{for(let a=1n;a*a<p;a++)for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p)return [a,b];throw Error("prime")};
const parity=(x,k)=>Array.from({length:k},(_,i)=>(x>>i)&1).reduce((a,b)=>a+b,0)%2;
const inc=(m,k,v=1)=>m.set(k,(m.get(k)||0)+v);
const same=(a,b)=>a.size===b.size&&[...a].every(([k,v])=>b.get(k)===v);
let results=[];
for(const primes of [[5,13,17,29,37,41,53,61,73,89],[5,13,17,29,37,101,109,113,137,149],[5,13,17,29,37,1009,1013,1021,1033,1049]]){
 const ps=primes.map(BigInt),gs=ps.map(factor),G=gs.reduce(mul,[1n,0n]),P=norm(G),rs=gs.map(([a,b],i)=>mod(-a*inv(b,ps[i]),ps[i]));
 const reduce=(z,H)=>sub(z,mul(H,mul(z,conj(H)).map(v=>round(v,norm(H)))));
 const residue=(z,i)=>mod(z[0]+rs[i]*z[1],ps[i]);
 let tags=[];
 for(let m=0;m<1024;m++)if(!parity(m&31,5)&&!parity(m>>5,5)){
  let tag=ps.map((_,i)=>(m>>i)&1);
  let x=mod(tag.reduce((s,v,i)=>{let Q=P/ps[i];return s+BigInt(v)*Q*inv(Q,ps[i])},0n),P);
  let z=reduce([x,0n],G);
  // Independent successive Gaussian CRT lift, not the rational CRT lift.
  let w=[0n,0n],H=[1n,0n];for(let i=0;i<ps.length;i++){let c=mod((BigInt(tag[i])-residue(w,i))*inv(residue(H,i),ps[i]),ps[i]);w=add(w,mul(H,[c,0n]));H=mul(H,gs[i]);w=reduce(w,H)}
  if(String(w)!==String(z)||ps.some((_,i)=>residue(z,i)!==BigInt(tag[i])))throw Error("CRT reconstruction mismatch");
  tags.push({z,m});
 }
 tags.sort((a,b)=>norm(a.z)<norm(b.z)?-1:norm(a.z)>norm(b.z)?1:a.m-b.m);
 for(const n of [8,16,32,64,128]){
  const T=tags.slice(0,2*n);
  for(const split of ["alternating","radial-halves"]){
   const A=T.filter((_,i)=>split==="alternating"?i%2===0:i<n),B=T.filter((_,i)=>split==="alternating"?i%2===1:i>=n);
   if(new Set(T.map(a=>String(a.z))).size!==2*n)throw Error("disjoint");
   let hist=new Map(),hist2=new Map(),groups=new Map(),supports=new Map(),X=0n,gg=0n;
   for(const a of A)for(const b of B){
    let v=sub(a.z,b.z),t=norm(v),d=ps.reduce((s,p,i)=>((a.m^b.m)>>i)&1?s:s*p,1n);
    if(!t||t%d||!ps.slice(0,5).some(p=>d%p===0n)||!ps.slice(5).some(p=>d%p===0n))throw Error("mixed pairs");
    inc(hist,t);X=X>t?X:t;gg=gcd(gg,t);
    let V=mul(v,v);if(!groups.has(t))groups.set(t,new Map());let g=groups.get(t);
    if(g.has(String(V))&&g.get(String(V)).d!==d)throw Error("support not sign-invariant");
    g.set(String(V),{V,v,d});
    inc(supports,d);
   }
   // Independent scalar arithmetic and coordinate-derived tag support.
   for(const b of B)for(const a of A){let v=sub(a.z,b.z),t=norm(a.z)+norm(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);let d=ps.reduce((s,p,i)=>residue(v,i)===0n?s*p:s,1n);if(!supports.has(d)||t%d)throw Error("coordinate support");inc(hist2,t)}
   if(!same(hist,hist2))throw Error("histogram recount");
   let pairsOfSquares=0,differentSupports=0,lowNorms=0,lowNormSquares=0,packedNorms=0,packingCapSum=0,packingObserved=0,globalRigidNorms=0,distinctSquareCount=0,nontrivialPacking=0;
   for(const [t,g] of groups){
    let vals=[...g.values()];distinctSquareCount+=vals.length;
    let Q=ps.reduce((a,p)=>t%p===0n?a*p:a,1n);
    if(P>2n*t*Q){globalRigidNorms++;if(vals.length!==1)throw Error("global rigidity")}
    for(let i=0;i<vals.length;i++)for(let j=0;j<i;j++){
      let a=vals[i],b=vals[j],D=a.d*b.d/(gcd(a.d,b.d)**2n),L=P/D;
      if(norm(sub(a.V,b.V))%(L*L)!==0n||norm(sub(a.v,b.v))*norm(add(a.v,b.v))%(L*L)!==0n||L>2n*t)throw Error("cross support CRT");
      pairsOfSquares++;if(D>1n)differentSupports++;
    }
    if(P>2n*t){
      lowNorms++;lowNormSquares+=vals.length;
      let qs=ps.filter(p=>t%p===0n),V=0;
      for(let m=0;m<(1<<qs.length);m++){
       let s=qs.reduce((a,p,i)=>m>>i&1?a*p:a,1n);
       if(2n*t*s*s<P)V++;
      }
      let cap=Math.floor((1<<qs.length)/V);
      if(vals.length>cap)throw Error("weighted ball packing");
      packedNorms++;packingCapSum+=cap;packingObserved+=vals.length;if(V>1)nontrivialPacking++;
    }
   }
   results.push({primes,n,split,pairs:n*n,K:hist.size,gcd:String(gg),P:String(P),X:String(X),distinctSquareCount,pairsOfSquares,differentSupports,lowNorms,lowNormSquares,globalRigidNorms,packedNorms,packingCapSum,packingObserved,nontrivialPacking,coordinates:{A:A.map(a=>a.z.map(String)),B:B.map(b=>b.z.map(String))}});
  }
 }
}
return results;
}
console.log(JSON.stringify(experiment(),null,2));
