'use strict';
function seedChecks(model){
  const S=10n**22n,big=1000000000000n,mi=(a,b)=>a<b?a:b,ma=(a,b)=>a>b?a:b;
  const lo=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,hi=(a,b)=>-lo(-a,b);
  const A=(u,v)=>[u[0]+v[0],u[1]+v[1]],B=(u,v)=>[u[0]-v[1],u[1]-v[0]];
  const M=(u,v)=>{const e=[u[0]*v[0],u[0]*v[1],u[1]*v[0],u[1]*v[1]];return [lo(e.reduce(mi),S),hi(e.reduce(ma),S)]};
  const Q=u=>[u[0]<=0n&&u[1]>=0n?0n:lo(mi(u[0]**2n,u[1]**2n),S),hi(ma(u[0]**2n,u[1]**2n),S)];
  const twice=u=>[2n*u[0],2n*u[1]];
  const cut=(u,v)=>[ma(u[0],v[0]),mi(u[1],v[1])];
  const pts=model.xy.map(p=>p.map(c=>[(BigInt(c)-3n)*big,(BigInt(c)+3n)*big]));
  const disp=(i,j)=>pts[i].map((x,k)=>B(pts[j][k],x));
  const dist=(i,j)=>{const [u,v]=disp(i,j);return A(Q(u),Q(v));};
  const palette=Array(5).fill(null);let e=0;
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){
    const color=Number(model.word[e++]),r=dist(i,j);
    if(!(color>=0&&color<5))throw Error('illegal old label');
    palette[color]=palette[color]?cut(palette[color],r):r;
  }
  if(palette.some(p=>!p||p[0]<=0n||p[0]>p[1]))throw Error('empty old radius');
  for(let i=0;i<5;i++)for(let j=0;j<i;j++){const v=cut(palette[i],palette[j]);if(v[0]<=v[1])throw Error('old radii overlap')}
  const D=[palette.map(x=>x[0]).reduce(ma),9n*palette.map(x=>x[1]).reduce(ma)];
  const good=[],bad=[];
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)for(let k=j+1;k<7;k++){
    const [a,b]=disp(i,j).map(twice),[c,d]=disp(i,k).map(twice),det=B(M(a,d),M(b,c));
    if(det[1]<0n||0n<det[0]){good.push([i,j,k]);continue}
    const sides=M(M(dist(i,j),dist(i,k)),dist(j,k)),area=M(Q(det),D);
    if(!(area[1]<4n*sides[0]))throw Error('near-collinear circumcircle not excluded');
    bad.push([i,j,k]);
  }
  let cover=0;
  for(let m=0;m<128;m++){
    const count=Array.from({length:7},(_,i)=>(m>>i)&1).reduce((a,b)=>a+b,0);
    if(count<5)continue;
    if(!good.some(t=>t.every(i=>(m>>i)&1)))throw Error('missing old-spoke chart');
    cover++;
  }
  return {family:model.family,idx:model.idx,ordinal:model.ordinal,good:good.length,nearCollinear:bad.length,oldMasks:cover};
}
module.exports=seedChecks;
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),file=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
  const rows=file('seven-physical-observer-inputs.json').map(seedChecks);
  if(JSON.stringify(rows)!==JSON.stringify(file('physical-observer-seed-receipt.json')))throw Error('frozen receipt differs');
  console.log(JSON.stringify({models:rows.length,good:rows.reduce((n,r)=>n+r.good,0),nearCollinear:rows.reduce((n,r)=>n+r.nearCollinear,0),oldMasks:rows.reduce((n,r)=>n+r.oldMasks,0)}));
}
