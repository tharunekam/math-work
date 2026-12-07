'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),crypto=require('node:crypto');
const read=(dir,name)=>JSON.parse(fs.readFileSync(path.join(dir,name),'utf8'));
function verify(radius,src,dir,regenerated){
 const {frame,check}=require(path.join(src,'euclidean-translation-certificates.cjs'));
 const {smallK}=require(path.join(src,'verify-principal-and-cusp-through-50.cjs'));
 const spec=read(dir,'upper-original-rotations-'+radius+'-index.json');
 if(spec.radius!==radius||!spec.parts.every((n,i)=>n==='upper-original-rotations-'+radius+'-part-'+i+'.json'))throw Error('source inventory');
 const raw=zlib.gunzipSync(Buffer.from(spec.parts.map(n=>read(dir,n)).join(''),'base64'));
 if(raw.length!==spec.bytes||crypto.createHash('sha256').update(raw).digest('hex')!==spec.sha256)throw Error('physical census checksum');
 const q=JSON.parse(raw),cuts=new Map(),extra=read(dir,'upper-rotation-'+radius+'-extended-frames.json');
 if(regenerated){const z=JSON.parse(fs.readFileSync(regenerated,'utf8'));if(JSON.stringify(q)!==JSON.stringify(z))throw Error('original census regeneration');}
 for(const w of [...q.frames,...read(dir,'odd-gap59-upper-euclidean-frames.json'),...extra]){
  const [n,b,z,x,e,h,s,t]=w,f=frame(n,z,x),raw=(f.b%n+n)%n;
  if(e!==Math.min(raw,n-raw)||s!==(e===raw?1:-1)||h!==f.cost||h>e||b!==Math.ceil((e+h)/2)||h+Math.abs(t)>b)throw Error('Euclidean certificate');
  check(n,s*b,z,x,t,h+Math.abs(t));cuts.set(n,Math.min(cuts.get(n)||Infinity,b));
 }
 let Fa=0,Fb=1;for(let i=0;i<radius+4;i++)[Fa,Fb]=[Fb,Fa+Fb];
 if(q.radius!==radius||q.minimumLevel!==7003||q.minimumSplit!==46||!smallK(7003,45).diameterTooLarge||4*20365011074>=7003**3/2||q.projectiveBall!==2*Fa-6||q.layers.reduce((x,y)=>x+y,0)!==q.projectiveBall)throw Error('integral and signed volume bounds');
 let prev=0,cases=0;const distances={};
 for(const [n,rows]of q.byLevel){
  if(n<=prev||n%2!==1||n<7003||n>q.height+1)throw Error('modulus');prev=n;
  const keys=new Set();
  for(const [i,j,side,h]of rows){
   if(i<46||j<i||j-i>1||200*j>93*n||side!==0&&side!==1||h<0||h>radius||keys.has([i,j,side].join()))throw Error('rotated split candidate');
   keys.add([i,j,side].join());cases++;distances[h]=(distances[h]||0)+1;
   if(j<(cuts.get(n)||Infinity)&&!smallK(n,i).diameterTooLarge&&!smallK(n,j).diameterTooLarge)throw Error('surviving pair '+[n,i,j,side,h]);
  }
 }
 return {radius,ball:q.projectiveBall,height:q.height,modulusTests:q.modulusTests,physicalHits:q.physicalHits,firstFramePruned:q.framePruned,cases,candidateModuli:q.byLevel.length,initialFrames:q.frames.length,extraFrames:extra.length,distances,rotatedSeparation:radius+1};
}
module.exports={verify};
if(require.main===module){const radius=Number(process.argv[2]||40),dir=process.env.W248_PACKET_DIR||__dirname,src=process.env.W248_SOURCE_DIR||dir;console.log(JSON.stringify(verify(radius,src,dir,process.argv[3])));}
