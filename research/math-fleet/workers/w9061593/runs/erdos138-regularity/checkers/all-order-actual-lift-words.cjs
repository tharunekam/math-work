"use strict";
function verifyArbitraryDepth() {
  const mod = (x,p) => (x%p+p)%p;
  let seed=8877523, paths=0, sites=0, trueSites=0, depthMax=0;
  const random = n => {seed=(Math.imul(seed,1103515245)+12345)>>>0;return (seed>>>8)%n;};
  for(let depth=0;depth<=9;depth++)for(let sample=0;sample<8;sample++){
    const levels=Array.from({length:depth},() => {
      const p=BigInt([97,101,103,107,109][random(5)]);
      const q=BigInt(1+random(3));
      const width=1n+BigInt(random(Number(p/q)));
      return {p,q,width,a:BigInt(random(Number(p)))};
    });
    const start=BigInt(random(63)-19),stride=BigInt(1+random(6))*(random(2)?1n:-1n);
    const low=BigInt(random(24)-3),hi=low+BigInt(1+random(72)),W=49,maskCount=2**depth;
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
    depthMax=Math.max(depthMax,depth);
  }
  return {depthMax,trees:(depthMax+1)*8,paths,sites,trueSites};
}
if(typeof module!=="undefined" && require.main===module)process.stdout.write(JSON.stringify(verifyArbitraryDepth(),null,2)+"\n");
