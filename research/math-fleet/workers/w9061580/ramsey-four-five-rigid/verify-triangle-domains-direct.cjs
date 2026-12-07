'use strict';
const {count,vertices,table}=require('./verify-minimum-deficit.cjs');
const {reduceTriangles}=require('./verify-triangle-domains.cjs');
function verify() {
 let family=0,singleton=0,broader=0,deleted=0;
 for(let steps=0;steps<2048;steps++){
  if(count(steps)!==5)continue;
  const g=Array(24).fill(0);
  for(let i=0;i<24;i++)for(let d=1;d<=11;d++)if(steps>>(d-1)&1)
    g[i]|=(1<<((i+d)%24))|(1<<((i+24-d)%24));
  const a=vertices(g[0]),b=vertices((0xffffff^g[0])&~1);
  if(a.reduce((s,x)=>s+count(g[x]&g[0]),0)!==30)continue;
  if(a.some(i=>{
    const m=g[i]&g[0];return count(m)<1||count(m)>4||vertices(m).some(j=>(g[j]&m)!==0);
  }))continue;
  function pack(s,sites){return sites.reduce((n,j,k)=>n|((s>>j&1)<<k),0)}
  const A=a.map(i=>pack(g[i],a)),B=b.map(j=>pack(g[j],b)),P={A,B,ta:table(A),tb:table(B)};
  const rows=a.map(i=>pack(g[i],b)),cols=b.map(j=>pack(g[j],a));
  family++;
  if(!reduceTriangles(P,rows.map(x=>[x]),cols.map(x=>[x])))throw Error('Physical positive fixture lost');
  singleton++;
  const wide=reduceTriangles(P,rows.map((x,i)=>[x,x^(1<<(i%13))]),cols.map((x,j)=>[x,x^(1<<(j%10))]));
  if(!wide||rows.some((r,i)=>!wide.rows[i].includes(r))||cols.some((c,j)=>!wide.cols[j].includes(c)))throw Error('Witness lost in domains');
  broader++;
  for(let i=0;i<10;i++)for(const j of vertices(rows[i])) {
    const r=rows.slice(),c=cols.slice();r[i]^=1<<j;c[j]^=1<<i;
    if(reduceTriangles(P,r.map(x=>[x]),c.map(x=>[x])))throw Error('Deleted triangle edge survived its exact moments');
    deleted++;
  }
 }
 if(!family)throw Error('No positive control');
 return {family,singleton,broader,deleted};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};