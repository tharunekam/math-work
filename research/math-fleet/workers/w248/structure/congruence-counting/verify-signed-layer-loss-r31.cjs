'use strict';
const {exactSignedLayerLoss}=require('./signed-layer-loss-by-representatives.cjs'),{physicalInitialLayers}=require('./direct-initial-signed-layer-traversal.cjs');
function verifyExactLoss(F){const controls=[];
 for(const [K,n0,n1] of [[9,19,35],[11,23,55],[13,27,65],[15,31,58]]){const z=F(K,n0,n1),data=new Map(z.levels),base=[1,4,11],fib=[0,1];while(fib.length<K+3)fib.push(fib.at(-1)+fib.at(-2));for(let d=3;d<=K;d++)base[d]=4*fib[d+2];let checked=0,total=0;
  for(let n=n0;n<=n1;n++){const neg=x=>x?n-x:0,I=((n*n)*n+1),seen=new Set([I]);let wave=[I];const actual=[1];for(let d=1;d<=K;d++){const next=[];for(const k of wave){let u=k;const D=u%n;u=Math.floor(u/n);const C=u%n;u=Math.floor(u/n);const B=u%n,A=Math.floor(u/n);for(const [a,b,c,e]of [[B,neg(A),D,neg(C)],[neg(B),A,neg(D),C],[A,(A+B)%n,C,(C+D)%n],[A,(n+B-A)%n,C,(n+D-C)%n]]){const v=((a*n+b)*n+c)*n+e;if(!seen.has(v)){seen.add(v);next.push(v);}}}actual.push(next.length);wave=next;}
   const delta=new Map(data.get(n)||[]);for(let d=0;d<=K;d++)if(base[d]-(delta.get(d)||0)!==actual[d])throw Error('physical signed-layer census '+[n,d]);checked+=K+1;total+=seen.size;}
  controls.push({K,minN:n0,maxN:n1,signedLayers:checked,signedVertices:total});}return controls;}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){const small=verifyExactLoss(exactSignedLayerLoss);if(!eq(small,require('./signed-layer-loss-small-controls.json')))throw Error('literal signed groups');
 const data=require('./signed-layer-loss-r31-from-5001.json'),F=[0,1];while(F.length<34)F.push(F.at(-1)+F.at(-2));
 const base=Array.from({length:32},(_,k)=>k===0?1:k===1?4:k===2?11:4*F[k+2]);let min=base[31],gap=base[31]-base[30],att=[],gatt=[];
 for(const [n,row]of data.levels){const a=base.slice();for(const [k,v]of row)a[k]-=v;if(a.some((v,i)=>i>0&&v<=a[i-1]))throw Error('initial growth');const d=a[31]-a[30];if(a[31]<min){min=a[31];att=[n];}else if(a[31]===min)att.push(n);if(d<gap){gap=d;gatt=[n];}else if(d===gap)gatt.push(n);}
 if(data.K!==31||data.minN!==5001||data.maxN<2*data.rowHeight||data.levels.length!==1852||min!==14088568||gap!==5377292||!eq(att,[5016])||!eq(gatt,[5016]))throw Error('sharp initial counts');
 const checks=require('./signed-layer-loss-r31-physical-controls.json');if(!eq(checks.map(z=>z.n),[5016,5020,1341,1351,1663])||!eq(checks[0].signed.slice(-3),[5384844,8711276,14088568]))throw Error('independent extremizer');if(replay){if(!eq(data,exactSignedLayerLoss(31,5001,30000)))throw Error('all-level replay');for(const z of checks)if(!eq(z,physicalInitialLayers(z.n,31)))throw Error('independent physical prefix');}
 return {integral:base[31],minimum:min,minimumGrowth:gap,uniqueLevel:5016,exceptionalLevels:data.levels.length};}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={verify};