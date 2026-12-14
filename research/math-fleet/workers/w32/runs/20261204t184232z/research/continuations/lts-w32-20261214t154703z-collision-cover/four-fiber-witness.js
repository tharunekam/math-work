function growingFiber(){
 const mod=(x,p)=>(x%p+p)%p, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u-y*v],conj=([x,y])=>[x-y,-y],add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],N=([x,y])=>x*x-x*y+y*y,det=([x,y],[u,v])=>x*v-y*u,gcd=(a,b)=>b?gcd(b,a%b):a;
 let out=[];
 for(let ps of [[7],[7,13],[7,13,109],[7,13,19,109,127]]){
  let Q=ps.reduce((a,p)=>a*BigInt(p),1n),rs=ps.map(p=>Array.from({length:p},(_,r)=>r).filter(r=>(r*r+r+1)%p===0).map(BigInt)),xs=[],ys=[];
  for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]),[r,s]=rs[i];let y=0n;while(mod((s-r)*y,p)!==mod(-2n,p))y++;ys.push(y);xs.push(mod(-r*y,p))}
  function crt(a){let m=1n,x=0n;for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]);while(mod(x,p)!==a[i])x+=m;m*=p}return x}
  let a=[crt(xs),crt(ys)],alpha=[1n,Q],beta=[2n,Q],vectors=[alpha,conj(alpha)].flatMap(u=>[beta,conj(beta)].map(v=>mul(u,v))),B=vectors.map(v=>add(a,v)),A=[a,[0n,0n],[Q,0n],[0n,Q]];
  let M=A.map(u=>B.map(v=>N(sub(u,v)))),L=N(vectors[0]),labels=new Set(M.flat()),g=M.flat().reduce(gcd),R2=A.concat(B).reduce((r,z)=>N(z)>r?N(z):r,0n);
  if(new Set(A.concat(B).map(z=>z.join(","))).size!==8||M[0].some(x=>x!==L)||vectors.some(v=>mod(v[0],Q)!==2n||mod(v[1],Q)!==0n))throw Error("shape");
  let areaQuotients=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++){let d=det(sub(B[j],B[i]),sub(B[k],B[i]));if(!d||d%Q**3n)throw Error("det");areaQuotients.push(d/Q**3n)}
  for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]),[r,s]=rs[i];if(A.concat(B).some(([x,y])=>mod(x+r*y,p)&&mod(x+s*y,p)))throw Error("arms");if(M.flat().filter(x=>x%p===0n).length!==12)throw Error("coverage")}
  out.push({ps,Q,A,B,M,L,R2,K:labels.size,primitive:g,areaQuotients,actualPinFiber:4})
 }
 return JSON.parse(JSON.stringify(out,(_,v)=>typeof v==="bigint"?v.toString():v))
}
console.log(JSON.stringify(growingFiber(),null,2));
