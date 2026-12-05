'use strict';
const {mul,power,c2,c3}=require('./verify-extremal-first-spheres.cjs');
const must=(h,msg)=>{if(!h)throw Error(msg);},id=[1n,0n,0n,1n],tr=m=>m[0]+m[3];
function hexagons(){
 let checks=0;
 for(let n=2;n<=8;n++)for(let b=0;b<(1<<n);b++)for(let l=0;l<(1<<n);l++){
  const get=(x,k)=>(x>>((k+n)%n))&1;let d=0,permitted=true;
  for(let i=0;i<n;i++){
   const c=get(b,i),s=get(l,i),h=get(l,i+1);
   d+=2*s+(c^s^h)-c;
   if(s&&(!get(b,i-1)||!c||get(l,i-1)||h))permitted=false;
  }
  must(d>=0&&(d===0)===permitted,'axis equality');checks++;
 }
 return checks;
}
function coeff(bits,m){
 let x=0,y=0,z=0;for(let i=0;i<m;i++){
  const a=bits>>i&1,b=bits>>((i+1)%m)&1;if(a!==b)z++;else if(a)y++;else x++;
 }
 return [x,y,z];
}
function symbolic(){
 let cubes=0;
 for(let m=3;m<=13;m++)for(let b=0;b<1<<m;b++){
  const [x,y,z]=coeff(b,m);
  must(x+y+z===m&&z%2===0,'cube support');
  if(b===1)must(x===m-2&&y===0&&z===2,'singleton');
  if(m>=4&&b===3)must(x===m-3&&y===1&&z===2,'cyclic edge');
  if(m>=4&&b===5)must(x===m-4&&y===0&&z===4,'nonedge');cubes++;
 }
 const groups=[[0,1,2,0,2,1],[0,1,2,1,0,2]],observed=new Map(),expect=new Map();
 function accum(M,key,v){M.set(key,(M.get(key)||0)+v);}
 for(let bits=0;bits<64;bits++){
  const cof=coeff(bits,6);
  for(let j=0;j<2;j++){
   const vs=[0,0,0];groups[j].forEach((i,k)=>vs[i]+=bits>>k&1);accum(observed,[...cof,...vs].join(),1-2*j);
  }
 }
 // z²(xy-z²)² (u-w)(v²-uw).
 for(const [xyz,c] of [[[2,2,2],1],[[1,1,4],-2],[[0,0,6],1]])
  for(const [uvw,s] of [[[1,2,0],1],[[2,0,1],-1],[[0,2,1],-1],[[1,0,2],1]])
   accum(expect,[...xyz,...uvw].join(),c*s);
 for(const k of new Set([...observed.keys(),...expect.keys()]))must((observed.get(k)||0)===(expect.get(k)||0),'trace factor');
 const block=Array.from({length:31},(_,g)=>mul(c2,power(c3,g)));let cases=0;
 for(let a=0;a<=5;a++)for(let b=0;b<=15;b++)for(let c=0;c<=30;c++){
  const v=[a,b,c],q=groups.map(row=>tr(row.reduce((M,i)=>mul(M,block[v[i]]),id)));
  must((q[0]===q[1])===(a===c||2*b===a+c),'three-height trace surface');cases++;
 }
 const small=tr(groups[0].reduce((M,g)=>mul(M,block[g]),id));
 must(small===246015n,'nongeneric example');
 return {nonzeroCubeCoefficients:cubes,rationalTracePairTests:cases,smallModulus:String(small)};
}
function constants(){
 const Q=10n**12n,al=1348092734578n,au=al+1n,rl=974199082376n,ru=974199082381n;
 const l=3302775637731n,h=l+1n;must(l*l-3n*l*Q<Q*Q&&h*h-3n*h*Q>Q*Q,'lambda');
 must(al**4n<l*Q**3n&&au**4n>h*Q**3n,'alpha');
 const xl=l-(h*h*Q+Q*Q+l*l-1n)/(Q*Q+l*l),xu=h-l*l*Q/(Q*Q+h*h);
 must(rl*au**3n<xl*Q**3n&&ru*al**3n>xu*Q**3n,'isolated two');
 // alpha^(13d)=r^(-26)<2<r^(-28)=alpha^(14d).
 must(2n*rl**26n>Q**26n&&2n*ru**28n<Q**28n,'last index-one degree');
 must(ru**2000n*au**175n<Q**2175n&&rl**2000n*al**176n>Q**2176n,'threshold interval');
 return {lastIndexOneDegree:13};
}
function main(){return {axisChoices:hexagons(),symbolic:symbolic(),constants:constants()};}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports={main};
