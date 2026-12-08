function replay(){
 const P=[[5n,13n,17n],[101n,109n,113n]], p=P.flat(), f=[[2n,1n],[3n,2n],[4n,1n],[10n,1n],[10n,3n],[8n,7n]], q=p.reduce((a,b)=>a*b,1n), T=8192n;
 const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], sub=([x,y],[u,v])=>[x-u,y-v], N=([x,y])=>x*x+y*y, bar=([x,y])=>[x,-y], gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}, Z=([x,y])=>gcd(q,gcd(x,y)), cmp=(a,b)=>a<b?-1:a>b?1:0, prod=a=>a.reduce((a,b)=>a*b,1n);
 const all=new Map();
 for(const a of P[0])for(const b of P[1])for(const i of [-1,0,1,2])for(const j of [-1,3,4,5]){
  let g=[a*b,0n]; for(let k=0;k<p.length;k++)if(p[k]!==a&&p[k]!==b)g=mul(g,k===i||k===j?bar(f[k]):f[k]);
  const lim=T/(a*b), R=BigInt(Math.floor(Math.sqrt(Number(lim))));
  for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(x*x+y*y>0n&&x*x+y*y<=lim){const v=mul(g,[x,y]);all.set(v.join(","),v)}
 }
 const C=[...all.values()];if(C.some(v=>N(v)%q||N(v)>q*T||P.some(block=>block.every(l=>Z(v)%l))))throw Error("candidate failure");
 const rows=[]; let mixed=0, ordered=0, lineChecks=0;
 for(const c of [[0n,0n],[1234567n,2345678n]])for(const n of [96,192,384]){
  const rank=C.slice().sort((a,b)=>cmp(N(sub(a,c)),N(sub(b,c)))||cmp(a[0],b[0])||cmp(a[1],b[1]));
  const A=rank.filter(v=>(v[0]+v[1])%2n===0n).slice(0,n), B=rank.filter(v=>(v[0]+v[1])%2n!==0n).slice(0,n); if(A.length!==n||B.length!==n)throw Error("size");
  const pal=new Set(), hist=new Map();let minrow=n,maxfib=0,es=0,em=0,gg=0n;
  for(const a of A)for(const b of B){const l=N(sub(a,b));pal.add(l);gg=gcd(gg,l);mixed++;if(P.some(block=>block.every(p=>l%p)))throw Error("coverage")}
  for(const [X,Y] of [[A,B],[B,A]])for(const a of X){
   const rows=new Map();for(const b of Y){const l=N(sub(a,b));if(!rows.has(l))rows.set(l,[]);rows.get(l).push(b)}
   minrow=Math.min(minrow,rows.size);let e=0;
   for(const group of rows.values()){
    maxfib=Math.max(maxfib,group.length);
    for(const b of group)for(const c of group)if(b!==c){
     e++;ordered++;const d=gcd(Z(b),Z(c)), [x,y]=sub(b,c), g=gcd(x,y), v=[x/g,y/g], h=a[0]*v[0]+a[1]*v[1], M=N(v);
     const G=prod(p.filter(l=>h%l!==0n)), F=prod(p.filter(l=>h%l===0n&&M%l!==0n)), E=q/(F*G);
     if(g%G||gcd(d,G)!==1n||(g/G)%d||G*(g/G)**2n*M>4n*F*T*E)throw Error("collision constraints");
     for(const l of p.filter(l=>d%l===0n)){if(v[0]%l===0n&&v[1]%l===0n)throw Error("primitive step");lineChecks++}
     hist.set(d,(hist.get(d)||0)+1);
    }
   }
   es+=e;em=Math.max(em,e)
  }
  const Zs=A.concat(B).map(Z), maxN=A.concat(B).map(N).reduce((a,b)=>a>b?a:b,0n);
  rows.push({n,center:c.map(Number),K:pal.size,gcd:Number(gg),common_full:Number(Zs.reduce(gcd)),min_Z:Number(Zs.reduce((a,b)=>a<b?a:b)),types:[A,B].map(X=>new Set(X.map(Z)).size),min_row:minrow,max_fiber:maxfib,total_energy:es,max_energy:em,collision_gcd_hist:[...hist].sort((a,b)=>cmp(a[0],b[0])).map(([k,v])=>[Number(k),v]),max_height_sq:Number(maxN)});
 }
 return {q:Number(q),T:Number(T),candidates:C.length,rows,mixed,ordered,lineChecks}
}
console.log(JSON.stringify(replay(),null,2));
