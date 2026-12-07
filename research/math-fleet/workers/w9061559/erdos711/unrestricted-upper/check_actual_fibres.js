"use strict";
// Check the actual middle-row fibres and the endpoint estimates from the
// uniform 4/3-exponent proof. Small rational comparisons use common integer
// denominators. The final quotient fields are numerical diagnostics.
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;}
function divisors(n){const out=[];for(let i=1;i*i<=n;++i)if(n%i===0){
  out.push(i);if(i*i!==n)out.push(n/i);
}return out;}
function phi(n){let x=0;for(let j=1;j<=n;++j)if(gcd(j,n)===1)++x;return x;}
function replay(X,L,D,starts){
  if(!Number.isInteger(L)||L<4||L%2||D.length!==starts.length||new Set(D).size!==D.length)
    throw Error("invalid test configuration");
  const H=X*L, m=D.length, rows=[], degrees=new Map(), fibre=new Map(), pair=(u,v)=>u+','+v;
  for(let i=0;i<m;++i){
    const d=D[i],a=starts[i];
    if(d<=X/2||d>X||a<0||a+(L-1)*d>=H)throw Error("outside prescribed interval");
    const list=Array.from({length:L},(_,j)=>a+j*d);
    rows.push(list);for(const u of list)degrees.set(u,(degrees.get(u)||0)+1);
    for(const u of list)for(const v of list)if(u!==v){const h=pair(u,v);fibre.set(h,(fibre.get(h)||0)+1);}
  }
  let pairSum=0,excess=0,fibreSq=0,maxFibre=0,intersectionSum=0,gcdSq=0;
  for(const r of fibre.values()){pairSum+=r;excess+=r*(r-1);fibreSq+=r*r;maxFibre=Math.max(maxFibre,r);}
  for(let i=0;i<m;++i){
    const sites=new Set(rows[i]);
    for(let j=0;j<m;++j)if(i!==j){
      const common=rows[j].filter(y=>sites.has(y)).length;
      intersectionSum+=common*(common-1);
      const g=gcd(D[i],D[j]);gcdSq+=g*g;
      const mul=BigInt(common*(common-1))*(BigInt(D[i])*BigInt(D[j]))**2n;
      if(mul>2n*BigInt(H*g)**2n)throw Error("two distinct sites in both rows");
    }
  }
  if(excess!==intersectionSum||pairSum!==m*L*(L-1)||fibreSq!==excess+pairSum)
    throw Error("true fibre identities");
  if(BigInt(excess)*BigInt(X)**2n>32n*BigInt(L)**2n*BigInt(gcdSq))throw Error("intersection bound");
  const tau=Array.from({length:X+1},(_,i)=>i?divisors(i).length:0);
  const ph=Array.from({length:X+1},(_,i)=>i?phi(i):0);
  let s1sum=0,kernel=0,kernelBound=0,complementaryChecks=0;
  for(const e of D){
    const ds=divisors(e);
    const sigma1=ds.reduce((a,b)=>a+b,0);s1sum+=sigma1;
    let gs=0;for(let f=1;f<=X;++f)gs+=gcd(e,f)**2;
    if(gs>X*sigma1)throw Error("row-square gcd bound");
    for(const f of D){
      let bvalue=0;for(const b of ds)bvalue+=(e/b)*gcd(b,f);
      if(bvalue>sigma1*tau[gcd(e,f)])throw Error("bivariate kernel bound");
      kernel+=bvalue/e;kernelBound+=sigma1/e*tau[gcd(e,f)];
    }
  }
  const occ=Array(H+1).fill(0);
  for(let d=Math.floor(X/2)+1;d<=X;++d)for(let t=d;t<=H;t+=d)++occ[t];
  for(let i=0;i<m;++i)for(const u of degrees.keys()){
    const e=D[i];let numerator=0,obs=0;
    for(const b of divisors(gcd(e,starts[i]-u)))if(b<=2*L)numerator+=(e/b)*ph[b];
    for(const v of rows[i])if(v!==u)obs+=occ[Math.abs(v-u)];
    if(BigInt(obs*e)>8n*BigInt(L*numerator))throw Error("short complementary divisors");
    ++complementaryChecks;
  }
  // Exercise midpoint recovery co-per-row, retaining only sites of degree >= 2
  // so finite tests genuinely remove endpoints in all three roles.
  let trips=0,accepted=0,actualPaths=0,largestImage=0;
  const image=new Map();
  for(let i=0;i<m;++i){const row=rows[i];
    for(let j=0;j<L;++j)for(let k=j%2;k<L;k+=2)if(k!==j){
      ++trips;const u=row[j],w=row[k],x=(u+w)/2;
      if(!Number.isInteger(x)||!row.includes(x))throw Error("bad midpoint");
      if([u,x,w].some(z=>degrees.get(z)<2))continue;
      ++accepted;
      for(let h=0;h<m;++h)if(h!==i&&rows[h].includes(u)){
        const key=[D[h],x,w].join(","),old=image.get(key)||0;
        if((w-2*x+starts[h])%D[h]!==0 || old+1>fibre.get(pair(u,w)))
          throw Error("image-fibre or residue-class recovery failed");
        image.set(key,old+1);largestImage=Math.max(largestImage,old+1);++actualPaths;
      }
    }
  }
  return {X,L,rows:m,sites:degrees.size,orderedPairMass:pairSum,sharedOrderedPairExcess:excess,
    maximumActualFibre:maxFibre,midpointTriples:trips,triplesWithThreeHighSites:accepted,
    retainedPaths:actualPaths,largestImageFibre:largestImage,complementaryChecks,
    bivariateKernelSum:kernel,bivariateMajorantSum:kernelBound};
}
function main(){
  return {examples:[[36,16,1],[54,22,2],[77,24,3],[100,32,4],[128,22,5]].map(([X,L,t])=>{
    const D=[],A=[];
    for(let d=Math.floor(X/2)+1;d<=X;++d)if((d+t)%5!==0){
      D.push(d);const room=X*L-1-(L-1)*d;
      A.push(t%2?Math.floor((X-d)*L/2):(Math.imul(217,d)+3*t)%(room+1));
    }
    return replay(X,L,D,A);
  })};
}
if(require.main===module)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={replay};
