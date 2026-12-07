"use strict";
const insist=(v,m)=>{if(!v)throw Error(m)};
const Q=(1n<<1279n)-1n;
let ll=4n;for(let i=0;i<1277;i++)ll=(ll*ll-2n)%Q;
insist(ll===0n,"1279-bit Lucas-Lehmer primality certificate");
const pow=(a,k)=>a**BigInt(k), L=256n, mod=x=>((x%Q)+Q)%Q;
function lifts(panels){
  const half=panels/2, z=Array.from({length:panels-1},(_,j)=>pow(L,j));
  z.push(z.reduce((s,v,j)=>s+BigInt(j<half?1:-1)*v,0n));
  const vertices=[];for(let j=0;j<panels;j++)for(let i=0;i<2;i++)for(let k=0;k<2;k++){
    const x=pow(L,20+j)+BigInt(i), y=pow(L,40+j)+BigInt(k), xyz=x*y*z[j];
    vertices.push({x,y,z:z[j],xy:x*y,xyz,good:13n*xyz+7n*x*y+3n*x-8n*z[j]+1n,sign:(j<half?1:-1)*(i===k?1:-1)});
  }return vertices;
}
function exhaustive(panels){
  const a=lifts(panels),n=a.length,raw=new Map(),perturbed=new Map();let good=0,bad=0;
  const sums=[[0n,0n,0n,0n]];
  for(let i=0;i<n;i++){const v=a[i],count=sums.length;
    for(let j=0;j<count;j++){
      const [x,z,f,e]=sums[j];
      sums.push([x+v.xy,z+v.xyz,f+v.good,e+v.good+(i===0?1n:0n)]);
    }
  }
  for(const [x,z,f,e] of sums){
    const g=mod(x)+(mod(z)<<1279n)+(mod(f)<<2558n), b=mod(x)+(mod(z)<<1279n)+(mod(e)<<2558n);
    const m=raw.get(g)||0,t=perturbed.get(b)||0;good+=2*m+1;bad+=2*t+1;raw.set(g,m+1);perturbed.set(b,t+1);
  }
  insist(good===sums.length+2 && bad===sums.length,"unordered collision count");
  return {vertices:n,allSubsetSums:sums.length,goodOrderedCollisions:good,badOrderedCollisions:bad};
}
const big=lifts(16), coef=new Set(),used=new Set();
for(let j=0;j<16;j++){
  for(const u of [20+j,40+j,60+2*j]){insist(!coef.has(u),"coefficient position conflict");coef.add(u);}
}
for(const v of big)used.add(v.x.toString()+"/"+v.y+"/"+v.z);
insist(used.size===64,"distinct actual vertices");
const score=f=>big.reduce((t,v)=>t+BigInt(v.sign)*f(v),0n);
for(const projection of [v=>1n,v=>v.x,v=>v.y,v=>v.z,v=>v.xy,v=>v.x*v.z,v=>v.y*v.z,v=>v.xyz,v=>v.good])
  insist(score(projection)===0n,"distinguished balanced relation");
const broken=score(v=>v.good+(v===big[0]?1n:0n));insist(broken===1n,"output breaks the sole relation");
insist(big.reduce((t,v)=>t+v.xy,0n)<Q,"signed xy fits chosen prime");
insist(big.reduce((t,v)=>t+(v.z<0n?-v.z:v.z),0n)<Q,"post-parity z fits chosen prime");
const diag=1n<<64n, den=1n<<128n;
console.log(JSON.stringify({primeBits:1279,lucasLehmerResidue:ll.toString(),exhaustiveSmallArrangements:[exhaustive(2),exhaustive(4)],fullEightArrangement:{panels:16,actualDistinctVertices:used.size,independentDigitPositions:coef.size,normalizedSignedCoordinateMoments:9,brokenOutputResidual:broken.toString(),subsets:diag.toString(),respectedRieszNumerator:(diag+2n).toString(),unrespectedRieszNumerator:diag.toString(),sameDenominator:den.toString()}},null,2));
