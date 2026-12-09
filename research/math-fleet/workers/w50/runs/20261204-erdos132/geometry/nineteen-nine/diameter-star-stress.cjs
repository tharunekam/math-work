'use strict';
function count(pts,triangular){const D=pts.map(([a,b])=>pts.map(([c,e])=>(a-c)**2+(b-e)**2+(triangular?(a-c)*(b-e):0)));
 const R={sets:0,centeredStars:0,threeOrMore:0,violations:0,tight:0,maxMinusN:{}};for(let mask=0;mask<1<<pts.length;mask++){
 const V=[];for(let m=mask;m;m&=m-1)V.push(31-Math.clz32(m&-m));const n=V.length;if(n<3)continue;R.sets++;let big=0,second=0;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const t=D[V[i]][V[j]];if(t>big){second=big;big=t;}else if(t<big&&t>second)second=t;}if(!second)continue;
 let center=mask,eL=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const a=V[i],b=V[j],t=D[a][b];if(t===big)center&=(1<<a)|(1<<b);if(t===second)eL++;}
 for(let m=center;m;m&=m-1){const o=31-Math.clz32(m&-m),d=V.filter(i=>D[o][i]===big).length,k=V.filter(i=>D[o][i]===second).length,cap=n-1+k-Math.max(k-2,0)-Math.max(d-2,0);R.centeredStars++;R.threeOrMore+=d>=3;R.violations+=eL>cap;R.tight+=eL===cap;R.maxMinusN[d]=Math.max(R.maxMinusN[d]??-Infinity,eL-n);}}
 return R;}
const grid=Array.from({length:16},(_,i)=>[i%4,Math.floor(i/4)]),arc=[[0,0],[-25,60],[-16,63],[0,65],[16,63],[25,60],[-30,40],[-14,48],[0,50],[14,48],[30,40],[0,8],[-8,25],[12,31],[5,16]];
function run(){return {square:count(grid,false),triangular:count(grid,true),circleArcs:count(arc,false)};}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run()));
