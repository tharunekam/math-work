"use strict";
function verifyArbitraryDepth() {
  const mod = (x,p) => (x%p+p)%p;
  let seed=8877523, paths=0, sites=0, trueSites=0, depthMax=0;
  const nonemptyByDepth=Array(10).fill(0), pointsByDepth=Array(10).fill(0);
  const random = n => {seed=(Math.imul(seed,1103515245)+12345)>>>0;return (seed>>>8)%n;};
  for(let depth=0;depth<=9;depth++)for(let sample=0;sample<8;sample++){
    let anchor=3n;
    const directed=sample>=4;
    const levels=Array.from({length:depth},() => {
      const p=BigInt([97,101,103,107,109][random(5)]);
      const q=BigInt(1+random(3));
      if(directed){
        const width=8n+BigInt(random(Number(p/q)-7));
        const dest=2n+BigInt(random(5)),a=mod(dest-q*anchor,p);
        anchor=dest;
        return {p,q,width,a};
      }
      const width=1n+BigInt(random(Number(p/q)));
      return {p,q,width,a:BigInt(random(Number(p)))};
    });
    const stride=BigInt(1+random(6))*(random(2)?1n:-1n),start=directed?3n-24n*stride:BigInt(random(63)-19);
    const low=directed?anchor-2n:BigInt(random(24)-3),hi=directed?anchor+4n:low+BigInt(1+random(72)),W=49,maskCount=2**depth;
    const occupancy=new Uint16Array(W),truth=[];
    for(let j=0;j<W;j++){
      let x=start+BigInt(j)*stride,ok=true;
      for(const A of levels){ if(x<0n||x>=A.width){ok=false;break;} const t=A.a+A.q*x; const n=t/A.p;
        if(n!==0n&&n!==1n)throw Error("true lift outside binary universe"); x=mod(t,A.p); }
      truth[j]=ok&&x>=low&&x<=hi;
    }
    for(let mask=0;mask<maskCount;mask++){
      let begin=-1,last=-1,first=0n,physicalStride=stride;
      for(const A of levels)physicalStride*=A.q;
      for(let j=0;j<W;j++){
        let x=start+BigInt(j)*stride,ok=true;
        for(let i=0;i<depth;i++){
          const A=levels[i];if(x<0n||x>=A.width){ok=false;break;}
          x=A.a+A.q*x-BigInt((mask>>i)&1)*A.p;
          if(x<0n||x>=A.p){ok=false;break;}
        }
        if(!ok||x<low||x>hi)continue;
        if(begin<0){begin=j;first=x;}else if(j!==last+1||x!==first+BigInt(j-begin)*physicalStride)throw Error("disconnected affine cut");
        last=j;if(++occupancy[j]!==1)throw Error("duplicate lift chain");
      }
      paths++;
    }
    for(let j=0;j<W;j++){if(occupancy[j]!==Number(truth[j]))throw Error("missing physical support");sites++;trueSites+=Number(truth[j]);}
    if(directed&&!truth[24])throw Error("anchored deep path disappeared");
    if(truth.some(Boolean))nonemptyByDepth[depth]++;
    pointsByDepth[depth]+=truth.reduce((sum,x)=>sum+Number(x),0);
    depthMax=Math.max(depthMax,depth);
  }
  return {depthMax,trees:(depthMax+1)*8,paths,sites,trueSites,nonemptyByDepth,pointsByDepth};
}
if(typeof module!=="undefined" && require.main===module)process.stdout.write(JSON.stringify(verifyArbitraryDepth(),null,2)+"\n");
