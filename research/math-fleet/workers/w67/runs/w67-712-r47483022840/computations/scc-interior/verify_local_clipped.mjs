function checkLocal(){
 let seed=712590, graphs=0,squares=0,faces=0,terms=0,strictDiscounts=0;
 const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>5)%n,gcd=(a,b)=>b?gcd(b,a%b):a;
 for(let ex=0;ex<3000;ex++){
  let n=2+rand(8),m=2+rand(8),t=1+rand(46),a=Array.from({length:n},()=>1+rand(22)),b=Array.from({length:m},()=>1+rand(22));
  let bits=Array.from({length:n},()=>Array.from({length:m},()=>rand(2)));
  const f=new Set();
  for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)for(let i=0;i<m;i++)if(!bits[u][i]&&bits[v][i])for(let j=0;j<m;j++)if(bits[u][j]&&!bits[v][j]){let fs=[`A ${u} ${i} ${v}`,`A ${v} ${j} ${u}`,`B ${i} ${v} ${j}`,`B ${j} ${u} ${i}`];f.add(fs[rand(4)]);squares++;}
  const ua=bits.map(e=>e.reduce((s,v,j)=>s+(1-v)*b[j],0)),ub=b.map((_,j)=>a.reduce((s,x,i)=>s+x*bits[i][j],0));let Q=1n;for(const u of [...ua,...ub])if(u)Q=Q*BigInt(u)/gcd(Q,BigInt(u));
  const ra=ua.map(u=>u<=t?Q:Q*BigInt(t)/BigInt(u)),rb=ub.map(u=>u<=t?Q:Q*BigInt(t)/BigInt(u));
  let wa=0n,wb=0n;const min=(x,y)=>x<y?x:y;
  for(const key of f){
   const [tag,...fields]=key.split(" "),[u,i,v]=fields.map(Number);
   if(tag==="A"){let h=b.reduce((s,y,d)=>s+y*bits[u][d]*(1-bits[v][d]),0);wa+=BigInt(a[u]*b[i]*a[v])*rb[i];wb+=BigInt(b[i]*h)*min(BigInt(a[u])*ra[u],BigInt(a[v])*ra[v]);if(rb[i]<Q)strictDiscounts++;}
   else{let h=a.reduce((s,y,d)=>s+y*(1-bits[d][u])*bits[d][v],0);wb+=BigInt(b[u]*a[i]*b[v])*ra[i];wa+=BigInt(a[i]*h)*min(BigInt(b[u])*rb[u],BigInt(b[v])*rb[v]);if(ra[i]<Q)strictDiscounts++;}
  }
  const sum=x=>x.reduce((s,a)=>s+a,0);
  let D=sum(a.map((p,i)=>p*Math.max(t-ua[i],0)**2))+sum(b.map((p,i)=>p*Math.max(t-ub[i],0)**2)),L=sum(a)+sum(b),gap=t**3-Math.max(t-L,0)**3-3*D;
  for(let W of [wa,wb]){let lhs=9n*W-Q*BigInt(gap);if(lhs<0n||lhs*lhs<45n*W*W)throw Error("sharp local charge");terms++;}
  graphs++;faces+=f.size;
 }
 return {graphs,alternating_squares:squares,selected_paths:faces,discounted_retained_paths:strictDiscounts,sharp_surd_comparisons:terms,seed:712590};
}

console.log(JSON.stringify(checkLocal(), null, 2));
