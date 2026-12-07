function independentConic(data){
  const ab=x=>x<0n?-x:x;
  function gc(a,b){while(b!==0n){const r=a%b;a=b;b=r}return ab(a)}
  function isPrime(p){if(p<2n)return false;for(let q=2n;q*q<=p;q++)if(p%q===0n)return false;return true}
  const totals={scopes:0,pairs:0,pairBlockTests:0,primeOccurrences:0,assignedLabelTests:0,pinnedCollisionTests:0,maximumRatioDecimalBound:0}, summaries=[];
  for(const s of data){
    const {m,r,n}=s,z=BigInt(s.z),a=BigInt(s.a),b=BigInt(s.b),c=BigInt(s.c),f=BigInt(s.f);
    if(a!==2n*z||b!==z*z+3n||c!==z*z-3n||b*b!==c*c+3n*a*a||gc(a,c)!==1n)throw Error("parameters");
    const Q=[0n,b,0n,f];const A=[],B=[],P=new Set;let height=0n;
    for(let i=0;i<m;i++)for(let j=0;j<r;j++){
      const pt={x:a*BigInt(i),y:c*BigInt(j)+Q[i%4],i,j};
      const key=pt.x+","+pt.y;if(P.has(key))throw Error("duplicate");P.add(key);
      if(ab(pt.x)>height)height=ab(pt.x);if(ab(pt.y)>height)height=ab(pt.y);
      ((i+j)%2?B:A).push(pt)
    }
    if(A.length!==n||B.length!==n||P.size!==2*n||height!==BigInt(s.H))throw Error("points");
    let p0=1n,p1=1n,allp=new Set,blocks=[];
    for(const block of s.blocks){
      const ps=[];
      for(let group of ["core","free"])for(let e of block[group]){
        const p=BigInt(e.p),rho=BigInt(e.residue);
        if(!isPrime(p)||p%4n!==1n||p<BigInt(block.start)||p>=2n*BigInt(block.start)||allp.has(p))throw Error("prime");
        allp.add(p);ps.push(p);if(group==="core")p0*=p;else p1*=p;
        const [k,h,d]=e.L.slice(0,3).map(BigInt);
        const value=(a*k)**2n+(c*h+b*d+(group==="free"?f:0n))**2n;
        if(value%p!==0n||(group==="core"?z:f)%p!==rho)throw Error("assigned label");
        totals.assignedLabelTests++;
      }
      blocks.push(ps);
    }
    if(p0!==BigInt(s.P0)||p1!==BigInt(s.P1)||height>=p0*p1)throw Error("period");
    let g=0n;const D=new Map;let localPins=0;
    for(const x of [...A,...B]){
      const opp=(x.i+x.j)%2?A:B;
      const pinD=new Map;
      for(const y of opp){
        const v=(x.x-y.x)**2n+(x.y-y.y)**2n;
        if(v<=0n)throw Error("zero");
        if((x.i+x.j)%2===0){
          for(const ps of blocks){if(!ps.some(p=>v%p===0n))throw Error("full mixed coverage");totals.pairBlockTests++}
          g=gc(g,v);D.set(v,(D.get(v)||0)+1);totals.pairs++
        }
        if(v===a*a+b*b){
          const label=[Math.abs(x.i-y.i),x.j-y.j,x.i%4,y.i%4].join(",");
          pinD.set(label,y)
        }
      }
      if(x.i%2===0){
        if(![...pinD.values()].some(y=>Math.abs(y.i-x.i)===1&&y.j===x.j&&y.i%4===1)||
           ![...pinD.values()].some(y=>Math.abs(y.i-x.i)===2&&Math.abs(y.j-x.j)===1&&y.i%2===0))throw Error("forced actual collision");
        totals.pinnedCollisionTests++;localPins++;
      }
    }
    if(g!==1n||D.size!==s.K||D.size!==n+(m-1)*(r-1)-1||localPins!==s.forcedPins)throw Error("palette");
    const exp=(p0*p1).toString().length-height.toString().length-1;
    if(exp>=0&&height*10n**BigInt(exp)>=p0*p1)throw Error("relative bound");
    totals.maximumRatioDecimalBound=Math.max(totals.maximumRatioDecimalBound,exp);
    totals.scopes++;totals.primeOccurrences+=allp.size;
    summaries.push({m,r,n,blocks:blocks.length,K:D.size,forcedPins:localPins,relativeHeightLessThanTenToMinus:exp,primes:allp.size});
  }
  return {totals,summaries};
}
const fs=require('fs');
console.log(JSON.stringify(independentConic(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
