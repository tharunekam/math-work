export function squareCubePrefixes(limit) {
  if(!Number.isSafeInteger(limit)||limit<3||limit>100000000000)throw Error("invalid bound");
  const M=Math.max(Math.ceil(Math.sqrt(limit)),Math.floor(limit/30000)),spf=new Uint32Array(M+1);
  for(let p=2;p<=M;p++)if(!spf[p]){
    spf[p]=p;if(p*p<=M)for(let j=p*p;j<=M;j+=p)if(!spf[j])spf[j]=p;
  }
  function factors(n){
    const z=[];while(n>1){const p=spf[n];let e=0;while(n%p===0){n/=p;e++;}z.push([p,e]);}return z;
  }
  const omega=new Uint8Array(M+1),free=new Uint8Array(M+1);free[1]=1;
  for(let n=2;n<=M;n++){
    const p=spf[n],m=n/p;omega[n]=omega[m]+(m%p?1:0);free[n]=free[m]&&m%p!==0?1:0;
  }
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
  const out=[];
  function assess(n,l,r){const word=l.concat(r).sort((x,y)=>x[0]-y[0]).map(([p,a])=>String(p)+String(a)).join("");
    if(word.length>String(n).length)return;
    const c=Number(word);if(100*c<n&&n<=10000*(c+1))out.push([n,word]);
  }
  for(let b=1;b*b*b<=limit;b+=2){
    if(b%5===0||!free[b])continue;
    const fb=factors(b),b3=b*b*b;
    for(let a=1;a*a*b3<=limit;a+=2){
      if(a%5===0)continue;
      const u=a*a*b3;if(u===1)continue;const powers=new Map(fb.map(([p])=>[p,3]));
      for(const [p,e]of factors(a))powers.set(p,(powers.get(p)||0)+2*e);
      const entries=[...powers],rad=entries.reduce((x,[p])=>x*p,1),gain=u/rad,base=100*10**entries.length;
      if(gain<=base)continue;
      assess(u,entries,[]);
      if(gain<=10*base)continue;
      for(let v=3;u*v<=limit;v+=2){
        if(v%5===0||!free[v]||gain<=base*10**omega[v]||gcd(u,v)!==1)continue;
        assess(u*v,entries,factors(v));
      }
    }
  }
  out.sort((x,y)=>x[0]-y[0]);
  if(out.some((x,i)=>i&&x[0]===out[i-1][0]))throw Error("nonunique square-cube representation");
  return out;
}