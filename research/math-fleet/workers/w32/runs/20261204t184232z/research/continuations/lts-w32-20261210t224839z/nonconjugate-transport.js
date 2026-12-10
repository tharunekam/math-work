// Exact integer experiment, no approximate angle or distance comparisons.
function experiment(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b,sub=([a,b],[c,d])=>[a-c,b-d],key=a=>a.join(","),mod=(a,p)=>(a%p+p)%p;
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const inv=(a,p)=>{let x=0n,y=1n,b=p;a=mod(a,p);while(a){let q=b/a;[b,a]=[a,b-q*a];[x,y]=[y,x-q*y]}if(b!==1n)throw Error("inverse");return mod(x,p)};
 const assert=(x,m)=>{if(!x)throw Error(m)};
 function run(F,s){
 F=F.map(f=>f.map(BigInt));let ps=F.map(norm),Q=ps.reduce((a,b)=>a*b,1n),m=2**F.length;
 let U=Array.from({length:m},(_,h)=>F.reduce((u,f,j)=>mul(u,h&(1<<j)?conj(f):f),[1n,0n]));
 let roots=U.map(([a,b])=>mod(-b*inv(a,Q),Q)); // (r+i)*conj(U) divisible Q iff r=-b/a
 // Correct root: for U=a+bi, (r+i)*conj(U)=(ar+b)+i(a-br).
 let A=[],B=[],C=[];
 for(let h=0;h<m;h++){
  assert(mul([roots[h],1n],conj(U[h])).every(x=>x%Q===0n),"root");
  for(let k=0;k<2*s;k++)A.push({h,k,z:mul(U[h],[roots[h]+Q*BigInt(k+1),1n])});
  for(let l=0;l<s;l++)for(let sg of [-1,1]){
   B.push({h,l,sg,z:mul(U[h],[roots[h]+Q*BigInt(l+1),1n+2n*BigInt(sg)])});
   C.push({h,l,sg,z:mul(U[h],[roots[h]+Q*BigInt(2*l+(sg===1?2:1)),5n])});
  }
 }
 const count=B=>{
  assert(new Set([...A,...B].map(x=>key(x.z))).size===A.length+B.length,"distinct disjoint");
  let pal=new Set(),g=0n,R=0n;for(let a of [...A,...B])R=R>norm(a.z)?R:norm(a.z);
  let checks=0,local=new Set(),support=Array.from({length:m},()=>new Set()),maxFiber=0,transport=new Map();
  for(let a of A){let row=new Map();for(let b of B){
   let d=norm(sub(a.z,b.z));assert(d===norm(a.z)+norm(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]),"dot replay");
   assert(d>0n,"positive");pal.add(d);g=gcd(g,d);row.set(d,(row.get(d)||0)+1);
   if(B===constructed){
    if(b.sg===1){let mask=(m-1)^(a.h^b.h);for(let j=0;j<ps.length;j++){assert((d%ps[j]===0n)===Boolean(mask&(1<<j)),"exact support");checks++}support[mask].add(d)}
    if(a.h===b.h){assert(d===Q*(Q*Q*BigInt(a.k-b.l)**2n+4n),"local label");local.add(d);let axes=transport.get(d)||new Set();axes.add(a.h);transport.set(d,axes)}
   }
  }maxFiber=Math.max(maxFiber,...row.values())}
  if(B===constructed){assert(g===1n,"primitive");assert(local.size===2*s,"local count");assert([...transport.values()].every(x=>x.size===m),"all axes");assert(support.every(x=>x.size>=s),"support floor")}
  return {K:pal.size,gcd:g,R,maxFiber,checks,local:local.size,transported:[...transport.values()].filter(x=>x.size===m).length,support:support.map(x=>x.size)};
 };
 const constructed=B;let c=count(B),control=count(C);
 return {F,ps,Q,s,n:A.length,constructed:c,control,completePairs:2*A.length**2,periodSquared:Q**4n,subperiod:c.R<Q**4n};
 }
 return [[[1,2],[3,2]],[[1,2],[3,2],[2,5]],[[1,2],[3,2],[2,5],[1,10]],[[1,2],[3,2],[2,5],[1,10],[10,7]]].flatMap(F=>[2,4,8].map(s=>run(F,s)));
}
console.log(JSON.stringify(experiment(),(_,v)=>typeof v==="bigint"?v.toString():v,2));
