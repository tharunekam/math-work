export function boxedHalf(v,policy,ray,nb){
  const n=v.length, sum=a=>a.reduce((s,x)=>s+x,0), S=sum(v);
  const weight=(x,m)=>x.reduce((s,t,k)=>s+t*((m>>k)&1),0);
  if(policy.kind==='physical'){
    const code=policy.endpoint[ray],m=Math.floor(code/(n+1)),k=code%(n+1);
    const y=v.map((x,i)=>2*x*((m>>i)&1));
    if(k<n)y[k]=S-sum(y);
    return y;
  }
  const I=policy.I,J=policy.J,style=policy.style||0;
  const rules=[(c,d,j)=>[c,j],(c,d,j)=>[c,-j],(c,d,j)=>[c,d,j],(c,d,j)=>[c,-d,-j],
    (c,d,j)=>[4*c-d,c,j],(c,d,j)=>[4*c+d,c,-j],(c,d,j)=>[2*c-d,-d,j],
    (c,d,j)=>[2*c+d,d,j],(c,d,j)=>[c,(j*7+3)%n],(c,d,j)=>[8*c-d,c,-j]];
  const y=v.map((w,i)=>2*w*((I>>i)&1));let left=S-sum(y);
  const order=v.flatMap((_,j)=>(J>>j)&1?[{j,r:rules[style](weight(v,I&nb[j]),weight(v,nb[j]),j)}]:[]);
  order.sort((a,b)=>{for(let i=0;i<a.r.length;i++)if(a.r[i]!==b.r[i])return a.r[i]-b.r[i];return a.j-b.j;});
  for(const {j} of order){const c=Math.min(left,2*v[j]);y[j]=c;left-=c;}
  while(left>0){
    let best=-1,cost=Infinity;
    for(let j=0;j<n;j++)if(y[j]<2*v[j]){
      const c=weight(y,nb[j]);
      if(c<cost||(c===cost&&(style%2?j>best:j<best))){cost=c;best=j;}
    }
    if(best<0)throw Error('short selector');
    const c=Math.min(left,2*v[best]-y[best]);y[best]+=c;left-=c;
  }
  return y;
}

