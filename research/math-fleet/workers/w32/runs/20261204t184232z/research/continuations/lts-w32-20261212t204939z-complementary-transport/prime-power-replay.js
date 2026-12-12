function primePowerReplay(){
 const N=([x,y])=>x*x+y*y,add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],sc=([x,y],s)=>[x*s,y*s],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],key=z=>z.join(","),check=(x,m)=>{if(!x)throw Error(m)};
 function gcd(x,y){if(x<0n)x=-x;if(y<0n)y=-y;while(y)[x,y]=[y,x%y];return x}
 function gaussian(p){for(let a=1;a*a<=p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("norm")}
 function run(classes,H,d,valid){
  const gs=classes.map(fs=>fs.reduce((t,[p,e])=>{for(let i=0;i<e;i++)t=mul(t,gaussian(p));return t},[1n,0n]));
  const qs=gs.map(N),M=qs.reduce((a,b)=>a/gcd(a,b)*b,1n),D=sc(d.map(BigInt),M),MM=M*M,W=[];
  for(let i=0;i<gs.length;i++)for(const h0 of H){let h=BigInt(h0),q=qs[i];if(gcd(h,q)!==1n)continue;const z=sc(mul(gs[i],gs[i]),h*(M/q));check(N(z)===MM*h*h,"unit norm");W.push({z,q,h})}
  const A=[[0n,0n],...W.map(({z})=>sub(sc(z,-1n),D))],B=A.map(a=>add(a,D));
  check(new Set(A.map(key)).size===A.length&&new Set(B.map(key)).size===B.length,"distinct");
  const S=new Set();for(const a of A)for(const b of B){const l=N(sub(a,b));check(l>0n,"disjoint");S.add(l)}
  const cert=[],reverse=new Set(),den=new Set();for(const l of S)den.add(MM/gcd(MM,l));
  for(const {z,q,h} of W){const l=N(add(z,sc(D,2n))),rd=MM/gcd(MM,l);check(S.has(l)&&S.has(MM*h*h),"actual mixed labels");
   if(valid)check(gcd(N(d.map(BigInt)),q)===1n&&rd===q,"exact prime power");else check(rd===q/13n,"sharp loss");
   cert.push([String(q),Number(h),String(rd)]);reverse.add(l)
  }
  return {classes,d,H,n:A.length,palette:S.size,witnesses:W.length,reverseLabels:reverse.size,denominatorClasses:den.size,certificates:cert,edges:A.length**2};
 }
 const classes=[[[13,1]],[[13,2]],[[13,3]],[[17,3]],[[101,2]],[[109,3]],[[1009,2]],[[13,2],[17,3]],[[13,3],[101,2]],[[109,2],[1009,2]]];
 const valid=[];for(const d of [[1,0],[1,2],[2,3],[4,1],[5,2],[6,1]]){
  if(classes.some(fs=>fs.some(([p])=>gcd(BigInt(d[0]**2+d[1]**2),BigInt(p))!==1n)))continue;
  for(const m of [9,31,61])valid.push(run(classes,Array.from({length:(m+1)/2},(_,i)=>2*i+1),d,true));
 }
 const sharp=run(Array.from({length:6},(_,i)=>[[13,i+1]]),[1,3,5,7],[2,3],false);
 return {valid,sharp,totalEdges:valid.reduce((s,r)=>s+r.edges,sharp.edges)};
}
console.log(JSON.stringify(primePowerReplay(),null,2));
