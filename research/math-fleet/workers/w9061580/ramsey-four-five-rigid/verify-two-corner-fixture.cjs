'use strict';
const {inputs,variance,vertices,count,checkRows}=require('./verify-minimum-deficit.cjs');
const {cornerIndex}=require('./verify-marked-corner.cjs');
const {checkTwoCorners}=require('./verify-two-corners.cjs');
function checkTwinFrame(A,index=cornerIndex(A.filter(g=>variance(g)>=6),true)) {
  let local;
  for(const g of A.filter(g=>variance(g)>=6))for(let v=0;v<10&&!local;v++)for(const u of vertices(g[v])) {
    const I=vertices(g[v]&~(1<<u)),J=vertices(g[u]&~(1<<v));
    if(I.length===1&&J.length===2){
      const ids=[v,u,...I,...J,...vertices(1023&~(g[v]|g[u]))];
      local=ids.map(i=>ids.reduce((m,j,k)=>m|((g[i]>>j&1)<<k),0));
      break;
    }
  }
  if(!local)throw Error('Missing literal fixture');
  const P={A:Array(10).fill(0),B:Array(13).fill(0)};
  function edge(g,i,j){g[i]|=1<<j;g[j]|=1<<i}
  for(const [i,j]of [[0,1],[0,2],[1,3],[2,4]])edge(P.A,i,j);
  for(let i=0;i<7;i++)for(let j=0;j<i;j++)if(local[i+3]>>(j+3)&1)edge(P.B,i,j);
  const F={u:0,Z:[1,2],S:3,W:8191^3,xz:127,xh:127,fixed:Array(10).fill(0)};
  const rows=Array(10).fill(0);rows[0]=3;rows[1]=rows[2]=127;
  for(let a of [3,4])for(let b=2;b<7;b++)if(local[2]>>(b+3)&1)rows[a]|=1<<b;
  for(let a=0;a<10;a++)F.fixed[a]=rows[a]&F.W;
  const rowDomains=rows.map((m,i)=>i===3||i===4?[m,m|1,m|2,m|3]:[m]);
  const columnDomains=Array.from({length:13},(_,b)=>{
    const m=rows.reduce((s,r,i)=>s|((r>>b&1)<<i),0);
    return b<2?[m,m|8,m|16,m|24]:[m];
  });
  function literalOK(a,m) {
    const ids=[23,0,a,10,11,12,13,14,15,16];
    const marks=rows.slice();marks[a]=m;
    function adjacent(i,j) {
      if(i>j)return adjacent(j,i);if(j===23)return i<10;
      if(j<10)return P.A[i]>>j&1;
      if(i<10)return marks[i]>>(j-10)&1;
      return P.B[i-10]>>(j-10)&1;
    }
    const g=ids.map((i,k)=>ids.reduce((s,j,t)=>s|(Number(k!==t&&adjacent(i,j))<<t),0));
    if(g.reduce((s,m)=>s+count(m),0)!==30||variance(g)<6)return false;
    for(let i=0;i<10;i++)for(let j=0;j<i;j++)if((g[i]>>j&1)&&(g[i]&g[j]))return false;
    for(let mask=0;mask<1024;mask++)if(count(mask)===5&&vertices(mask).every(i=>(g[i]&mask)===0))return false;
    return true;
  }
  let independent=0;
  for(const x of rowDomains[3])for(const y of rowDomains[4])if(literalOK(3,x)&&literalOK(4,y))independent++;
  function zero(){return {nodes:0,physicalLeaves:0,solutions:0}}
  const before=zero(),after=zero();checkRows(P,rowDomains,columnDomains,before);
  checkTwoCorners(P,F,rowDomains,columnDomains,after,index);
  if(before.physicalLeaves!==16||independent!==1||after.physicalLeaves!==independent)throw Error('Two-link regression');
  return {before,after,independentlyAllowed:independent};
}
if(require.main===module)console.log(JSON.stringify(checkTwinFrame(inputs()[0])));
module.exports={checkTwinFrame};