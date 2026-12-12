function farExperiment(){
 const primes=[[1,2],[3,2],[1,4],[5,2],[1,6],[5,4],[7,2],[5,6],[3,8],[5,8],[9,4],[1,10]].map(z=>z.map(BigInt));
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],neg=([a,b])=>[-a,-b],conj=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,sub=(a,b)=>add(a,neg(b)),det=([a,b],[c,d])=>a*d-b*c;
 const gcd=(x,y)=>y===0n?x:gcd(y,x%y);
 const rows=[];
 for(const h of [4,6,8,10,12])for(const H of [4,8,12]){
  const ps=primes.slice(0,h),pp=ps.map(N),full=(1<<h)-1;
  const P=t=>pp.reduce((a,p,j)=>t&(1<<j)?a*p:a,1n),Q=P(full);
  const fac=(t,j)=>t&(1<<j)?conj(ps[j]):ps[j];
  const alpha=t=>ps.reduce((a,z,j)=>mul(a,fac(t,j)),[1n,0n]);
  const tags=[];
  for(let s=1;s<full;s++)if(s<(full^s)){const p=P(s),q=Q/p;tags.push({s,cost:p>q?p:q})}
  tags.sort((a,b)=>a.cost<b.cost?-1:a.cost>b.cost?1:a.s-b.s);
  const sel=tags.slice(0,H/2).flatMap(x=>[x.s,full^x.s]);
  const run=ctl=>{
   const A=[],witness=[];
   const push=(t,b)=>{const j=A.length;A.push({t,b,z:mul(alpha(t),b)},{t,b:neg(b),z:neg(mul(alpha(t),b))});return j};
   push(0,[1n,0n]);push(full,[1n,0n]);
   for(const s of sel){
    const t=P(s)**2n>=Q?0:full,D=t^s;
    const gam=ps.reduce((a,_,j)=>(D&(1<<j))?mul(a,fac(t,j)):a,[1n,0n]);
    const b1=add([1n,0n],mul([-1n,1n],gam)),b2=add([1n,0n],mul([1n,1n],gam));
    const j=push(s,mul([0n,-1n],ctl?conj(b1):b1)),l=push(s,mul([0n,-1n],ctl?conj(b2):b2));
    witness.push([t===0?0:2,j,l]);
   }
   if(new Set(A.map(a=>a.z.join(","))).size!==A.length)throw Error("overlap");
   if(A.some(a=>a.z[0]%2n===0n||a.z[1]%2n!==0n))throw Error("parity");
   const B=A.map(a=>({t:a.t,b:mul([0n,1n],a.b),z:mul([0n,1n],a.z)}));
   const R2=A.reduce((a,b)=>N(b.b)>a?N(b.b):a,0n),palette=new Set(),mat=[];
   let edges=0,g=0n,predicates=0,farPairs=0,farTriples=0,uniqueStrong=0,supportPairs=0,strict=0;
   for(let i=0;i<A.length;i++){
    const a=A[i],active=ps.reduce((m,_,j)=>det(conj(fac(a.t,j)),a.b)%pp[j]!==0n?m|(1<<j):m,0),p=P(active),threshold=4n*R2*Q/p;
    const map=new Map(),row=[];
    for(let j=0;j<B.length;j++){
     const b=B[j],d=N(sub(a.z,b.z)),D=(a.t^b.t)&active;
     let S=0;
     for(let l=0;l<h;l++)if(active&(1<<l)){
      if(d%pp[l]!==0n){if(!(D&(1<<l)))throw Error("support subset");S|=1<<l;}
      else if(D&(1<<l)){if(det(fac(a.t,l),b.b)%pp[l]!==0n)throw Error("erased factor")}
      predicates++;
     }
     const er=P(D&~S);
     if(N(b.b)%er!==0n||P(D)>N(b.b)*P(S))throw Error("erasure budget");
     if(!map.has(d))map.set(d,[]);map.get(d).push({j,D,S});
     row.push(d);palette.add(String(d));edges++;g=gcd(g,d);
    }
    mat.push(row);
    for(const f of map.values()){
     let far=0;
     for(const u of f){
      if(P(u.D)**2n>=p)far++;
      if(P(u.D)>N(B[u.j].b)*threshold){uniqueStrong++;if(f.length!==1)throw Error("strong support injectivity")}
      for(const v of f)if(u.j<v.j){const e=N(sub(B[u.j].z,B[v.j].z));if(u.S!==v.S||e%(p*P(u.S))!==0n||P(u.S)>threshold)throw Error("support pair budget");supportPairs++}
     }
     farPairs+=far*(far-1)/2;farTriples+=far*(far-1)*(far-2)/6;
    }
    if(p> (threshold*R2)**2n){strict++;for(const f of map.values())for(const u of f)if(P(u.D)**2n>=p&&f.length!==1)throw Error("strict far injection")}
   }
   let actualWitness=0;
   for(const [i,j,l] of witness)if(mat[i][j]===mat[i][l]){actualWitness++;if(mat[i^1][j^1]!==mat[i^1][l^1])throw Error("antipodal")}
   if(!ctl&&actualWitness!==H)throw Error("construction witness");
   if(g!==2n)throw Error("primitive");
   return {n:A.length,K:palette.size,R2:String(R2),Q:String(Q),g:String(g),subperiod:R2<Q,edges,predicates,farPairs,farTriples,uniqueStrong,supportPairs,strict,actualWitness};
  };
  const constructed=run(false),control=run(true);
  if(constructed.R2!==control.R2||constructed.n!==control.n)throw Error("matched");
  rows.push({h,H,constructed,control});
 }
 return rows;
}
console.log(JSON.stringify(farExperiment(),null,2));
