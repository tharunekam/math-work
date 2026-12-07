function latticePowerBranch() {
  const cases=[];
  for(const N of [5,13,25,32,65,85,100,125,130,160,200,260,325,400]) {
    const side=2*N+1, n=side**2, freq=new Map(), shells=new Map();
    for(let a=0;a<=2*N;a++)for(let b=0;b<=2*N;b++){
      if(a===0&&b===0)continue;
      const d=a*a+b*b, signs=(a===0?1:2)*(b===0?1:2);
      freq.set(d,(freq.get(d)||0)+signs*(side-a)*(side-b)/2);
      if(a<=N&&b<=N)shells.set(d,(shells.get(d)||0)+signs);
    }
    const pairs=[...freq.values()].reduce((a,b)=>a+b,0);
    if(pairs!==n*(n-1)/2||[...shells.values()].reduce((a,b)=>a+b,0)!==n-1)throw Error("displacement count");
    const D=freq.size, s=shells.size-1, rare=[...freq.values()].filter(v=>v<=n).length, budget=rare+Math.floor(n/2);
    const [rad2,m]=[...shells].reduce((a,b)=>a[1]>b[1]?a:b);
    const B=[];
    for(let x=-N;x<=N;x++){
      if(x*x>rad2)continue;const y=Math.floor(Math.sqrt(rad2-x*x));
      if(y*y+x*x===rad2&&y<=N){B.push([x,y]);if(y>0)B.push([x,-y]);}
    }
    if(B.length!==m)throw Error("circle population");
    const old=new Set();
    for(let i=0;i<m;i++)for(let j=0;j<i;j++)old.add((B[i][0]-B[j][0])**2+(B[i][1]-B[j][1])**2);
    const dB=old.size;
    if(D>=budget||m>3*dB)throw Error("incidence");
    const mixed=m*s>4*D, canonical=m*s>4*budget;
    if(mixed&&BigInt(m)**8n>5390n**3n*BigInt(D)**3n*BigInt(dB)**4n)throw Error("mixed degree");
    if(canonical&&BigInt(m)**8n>(40n*BigInt(budget))**7n)throw Error("canonical bound");
    cases.push({halfSide:N,sites:n,coreSquaredRadius:rad2,coreSites:m,internalDistances:dB,outsiderRadii:s,globalDistances:D,rare,usesPowerBranch:mixed,usesCanonicalPowerBranch:canonical});
  }
  return cases;
}

console.log(JSON.stringify(latticePowerBranch(),null,2));
