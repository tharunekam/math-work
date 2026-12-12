function replay(expected){
 const primes=[[1,2],[3,2],[1,4],[5,2],[1,6],[5,4],[7,2],[5,6],[3,8],[5,8],[9,4],[1,10],[3,10],[7,8],[11,4],[7,10],[11,6],[13,2],[9,10],[7,12],[1,14]];
 const norm=([x,y])=>x*x+y*y;
 const dot=([a,b],[c,d])=>a*c+b*d,det=([a,b],[c,d])=>a*d-b*c;
 const multiply=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
 const gcdn=(x,y)=>y===0n?x:gcdn(y,x%y);
 let total={configurations:0,edges:0,fields:0,actualPairChecks:0,farPairChecks:0,tripleChecks:0,strictCases:0,noncleanErasedEdges:0,tagPairTests:0,noncenterPinPairTests:0,strictTagPairTests:0,noncenterStrictTagPairs:0,farTagPairEdges:0,improvements:0,worsened:0,ties:0}, per=[];
 for(const {h,H,k,constructed,control} of expected){
  const ps=primes.slice(0,h).map(z=>z.map(BigInt)),pp=ps.map(norm),F=(1<<h)-1;
  const P=m=>pp.reduce((z,p,j)=>m&(1<<j)?z*p:z,1n),Q=P(F);
  const fact=(t,j)=>[ps[j][0],t&(1<<j)?-ps[j][1]:ps[j][1]];
  const divides=(p,j,z)=>det(fact(p,j),z)%pp[j]===0n;
  const tags=[];
  for(let j=1;j<=H/2;j++){const t=(Number(BigInt(j)*2654435761n % (1n<<BigInt(h-2)))<<2)|2;tags.push(t,F^t)}
  for(let ctl=0;ctl<2;ctl++){
   const A=[{t:0,b:[1n,0n]},{t:F,b:[1n,0n]}];
   for(const t of tags){
    const cand=[];
    for(let x=-49;x<=51;x+=2)for(let y=-50;y<=50;y+=2){const z=[BigInt(x),BigInt(y)];if(divides(t^1,0,z)&&divides(t^2,1,z))cand.push(z)}
    cand.sort((x,y)=>Number(norm(x)-norm(y))||Number(x[0]-y[0])||Number(x[1]-y[1]));
    for(const z of cand.slice(0,k))A.push({t,b:[z[0],ctl?-z[1]:z[1]]});
   }
   for(const a of A){a.z=ps.reduce((z,_,j)=>multiply(z,fact(a.t,j)),a.b);a.active=F;for(let j=0;j<h;j++)if(divides(a.t^(1<<j),j,a.b))a.active^=1<<j}
   if(new Set(A.map(a=>a.z.join(","))).size!==A.length)throw Error("distinct");
   let n=A.length,R2=A.reduce((r,a)=>r>norm(a.b)?r:norm(a.b),0n),labels=new Set(),g=0n,edge=0,allPairChecks=0,farPairChecks=0,tripleChecks=0,farCounts=[],maxFar=[],erased=[0,0],maxFiber=0;
   const matrix=[];
   for(let i=0;i<n;i++){
    const a=A[i],p=P(a.active),bound=4n*R2*Q/p;
    const fibers=new Map(),far=new Map(),row=[];
    for(let j=0;j<n;j++){
     const b=A[j],d=norm(a.z)+norm(b.z)+2n*det(a.z,b.z),D=(a.t^b.t)&a.active;
     row.push(d);labels.add(String(d));g=gcdn(g,d);edge++;
     if(i<2&&j>=2&&[0,1].some(l=>(D&(1<<l))&&divides(a.t,l,b.b)))erased[i]++;
     if(!fibers.has(d))fibers.set(d,[]);fibers.get(d).push(j);
     if(P(D)**2n>=p){if(!far.has(d))far.set(d,[]);far.get(d).push(j)}
    }
    matrix.push(row);
    for(const f of fibers.values()){
     maxFiber=Math.max(maxFiber,f.length);
     for(let u=0;u<f.length;u++)for(let v=u+1;v<f.length;v++){
      const b=A[f[u]],c=A[f[v]],prod=P((a.t^b.t)&(a.t^c.t)&a.active),diff=norm(b.z)+norm(c.z)-2n*dot(b.z,c.z);
      if(diff<=0n||diff%(p*prod)!==0n||prod>bound)throw Error("pair");
      allPairChecks++;
     }
    }
    let mf=0,fc=0;
    for(const f of far.values()){
     mf=Math.max(mf,f.length);fc+=f.length;
     for(let u=0;u<f.length;u++)for(let v=u+1;v<f.length;v++){
      farPairChecks++;
      for(let w=v+1;w<f.length;w++){
       const ds=[f[u],f[v],f[w]].map(j=>(a.t^A[j].t)&a.active),prod=P(ds[0]&ds[1])*P(ds[0]&ds[2])*P(ds[1]&ds[2]);
       if(prod*prod<p)throw Error("triple");
       tripleChecks++;
      }
     }
    }
    if(i<2){farCounts.push(fc);maxFar.push(mf)}
   }
   const actual={n,K:labels.size,R2:String(R2),Q:String(Q),g:String(g),subperiod:R2<Q,strictTriple:Q>(4n*R2)**6n,edge,allPairChecks,farPairChecks,tripleChecks,farCounts,maxFar,erased,maxFiber};
   const want=ctl?control:constructed;
   for(const [key,val] of Object.entries(actual)){if(JSON.stringify(val)!==JSON.stringify(want[key]))throw Error("replay mismatch "+[h,H,k,ctl,key,JSON.stringify(val),JSON.stringify(want[key])]);total.fields++}
   total.configurations++;total.edges+=edge;total.actualPairChecks+=allPairChecks;total.farPairChecks+=farPairChecks;total.tripleChecks+=tripleChecks;total.strictCases+=Number(actual.strictTriple);if(!ctl)total.noncleanErasedEdges+=erased[0]+erased[1];
   const ids=[0,1,2,Math.floor(n/2),n-1];let strict=0,noncenter=0;
   for(let u=0;u<ids.length;u++)for(let v=u+1;v<ids.length;v++){
    const i=ids[u],l=ids[v],a=A[i],b=A[l],D=(a.t^b.t)&a.active&b.active,p=P(D);
    const bounds=[4n*R2*Q/P(a.active),4n*R2*Q/P(b.active)],counts=[],maxima=[];
    total.tagPairTests++;if(i>1||l>1)total.noncenterPinPairTests++;
    for(const s of [i,l]){
     const m=new Map();let c=0;
     for(let j=0;j<n;j++)if(P((A[s].t^A[j].t)&D)**2n>=p){c++;const d=matrix[s][j];m.set(d,(m.get(d)||0)+1)}
     counts.push(c);maxima.push(Math.max(0,...m.values()));total.farTagPairEdges+=n;
    }
    if(counts[0]+counts[1]<n)throw Error("two-pin coverage");
    if(bounds.every(B=>p>B**6n)){if(maxima.some(x=>x>2)||4*labels.size<n)throw Error("two-pin threshold");strict++;total.strictTagPairTests++;if(i>1||l>1){noncenter++;total.noncenterStrictTagPairs++}}
   }
   per.push({h,H,k,control:Boolean(ctl),strict,noncenter});
  }
  if(constructed.K<control.K)total.improvements++;else if(constructed.K>control.K)total.worsened++;else total.ties++;
 }
 return {total,per};
}
console.log(JSON.stringify(replay(require('./results.json')),null,2));
