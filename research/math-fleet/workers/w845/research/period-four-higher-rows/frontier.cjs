'use strict';
function frontier(H=100,alphabet=8) {
  if(alphabet!==8)throw Error('all normalized period-four rows required');
  const rows=Array.from({length:10},()=>[1,0,0,0]), host=[1], counts=Array(H+1).fill(0);
  const g=Array.from({length:10},()=>new Int32Array(H+1));for(let w=1;w<=9;w++)g[w][0]=1;
  const jobs=Array.from({length:H+1},()=>[]);
  for(let w=2;w<=9;w++)for(let j=1;j<=3;j++)jobs[w*j].push([w,j]);
  const unknown=[24];for(let n=1;n<=H;n++)unknown[n]=unknown[n-1]-jobs[n].length;
  let high=0,witness=null; counts[0]=2**24;
  const u=new Float64Array(H+1);u[0]=1;for(let w=2;w<=9;w++)for(let t=w;t<=H;t++)u[t]+=u[t-w];
  if(u.reduce((a,b)=>a+b,0)>=0x7fffffff)throw Error('unsafe integer bound');
  function advance(n,c) {
    if(n>H)return;
    if(c<jobs[n].length){
      const [w,j]=jobs[n][c];
      rows[w][j]=-1;advance(n,c+1);rows[w][j]=1;advance(n,c+1);rows[w][j]=0;
      return;
    }
    for(let w=2;w<=9;w++){
      let v=0;for(let j=0;j*w<=n;j++)v+=rows[w][j%4]*g[w-1][n-j*w];
      g[w][n]=v;
    }
    let z=0;for(let j=0;j<n;j++)z+=host[j]*g[9][n-j];
    for(const sign of [-1,1])if(Math.abs(z+sign)<=1){
      host[n]=sign;counts[n]+=2**unknown[n];
      if(n>high){
        high=n;witness={weightedDegree:n,host:host.slice(0,n+1).map(x=>x===1?'+':'-').join(''),higher:rows.slice(2).map(r=>r.slice())};
      }
      advance(n+1,0);
    }
  }
  advance(1,0);
  return {H,cases:2**24,maximumFlatDegree:high,weightedSuccessfulPrefixes:counts.slice(0,high+2),visits:counts.slice(1).reduce((a,b)=>a+b,0),witness};
}
module.exports={frontier};
if(require.main===module)console.log(JSON.stringify(frontier(),null,2));
