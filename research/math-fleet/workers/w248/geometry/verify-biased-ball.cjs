'use strict';
const WEIGHTS=require('./biased-ball-certificate.json').weights;
const population=16777216n,counts=WEIGHTS.map(BigInt),M=counts.length,grid=4096,depth=12,scale=10n**16n;
function ceil(a,b){return (a+b-1n)/b;}
const up=(a,b)=>ceil(a*b,scale),down=(a,b)=>a*b/scale;
function series(num,den){
 const a=(num-den)*scale/(num+den),b=ceil((num-den)*scale,num+den),aa=down(a,a),bb=up(b,b);
 let x=a,y=b,l=0n,h=0n;
 for(let j=0;j<18;j++){l+=x/BigInt(2*j+1);h+=ceil(y,BigInt(2*j+1));x=down(x,aa);y=up(y,bb);}
 return [2n*l,2n*h+ceil(3n*y,37n)]; // 2/(1-z²)<3 on [0,1/3]
}
const ln2=series(2n,1n);
function logI(num,den){if(num<den)throw Error('positive argument >=1 required');let h=0n;while(num>=2n*den){den*=2n;h++;}
 const z=series(num,den);return [h*ln2[0]+z[0],h*ln2[1]+z[1]];}
function certify(){
 if(counts.reduce((a,b)=>a+b,0n)!==population||counts.some(x=>x<=0n))throw Error('law');
 let cost=0n,H=0n;for(let k=1;k<=M;k++){cost+=counts[k-1]*BigInt(k+1);H+=counts[k-1]*logI(population,counts[k-1])[0];}
 let lo=Array(grid+1).fill(0n),hi=Array(grid+1).fill(0n);lo[0]=hi[grid]=1n;
 for(let d=0;d<depth;d++){
   const l=Array(grid+1).fill(0n),u=Array(grid+1).fill(0n);
   for(let j=0;j<=grid;j++)if(lo[j]||hi[j])for(let k=1;k<=M;k++){
     // All these quotient operands are exactly represented integers below 2^53.
     const den=k*grid+j,bot=Math.floor(grid*grid/den),top=Math.floor((grid*grid+den-1)/den);
     if(!(bot*den<=grid*grid&&grid*grid<(bot+1)*den&&(top-1)*den<grid*grid&&grid*grid<=top*den))throw Error('grid enclosure');
     if(hi[j])l[bot]+=hi[j]*counts[k-1];if(lo[j])u[top]+=lo[j]*counts[k-1];
   }
   lo=l;hi=u;
 }
 const mass=population**BigInt(depth);if(hi.reduce((a,b)=>a+b,0n)!==mass)throw Error('mass');
 let gamma=0n;
 for(let j=0;j<=grid;j+=64){
  let w=0n,moment=0n;for(let z=j;z<Math.min(j+64,grid+1);z++){w+=hi[z];moment+=hi[z]*BigInt(z);}
  if(!w)continue;
  for(let k=1;k<=M;k++){let den=w*BigInt(grid);gamma+=w*counts[k-1]*logI(BigInt(k)*den+moment,den)[1];}
 }
 return {cost,H,gamma,mass,h:1000000000n*H/(scale*cost),mu:ceil(1000000000n*gamma,mass*scale*cost)};
}
const r=certify();
if(r.h<439778743n||r.mu>224770485n)throw Error('entropy or norm enclosure');
if(65316n*(4n*224770485n-439778743n)>=30000n*1000000000n)throw Error('kernel collision exponent');
if(65316n*439778743n<287245n*100000000n)throw Error('ball population');
if((76798n-65316n)*11108n*10000n <= 3n*10000n*1000000000n-65316n*439778743n)throw Error('median bound');
console.log(JSON.stringify({digits:M,grid,depth,entropyPerCostLowerBillionths:r.h.toString(),normPerCostUpperBillionths:r.mu.toString(),costNumerator:r.cost.toString()}));
