'use strict';
const {evenReflected,reflected}=require('./reflected-odd-terminal.cjs');
const marks=[[1,0,0,1],[0,1,-1,0],[1,1,0,1],[1,-1,0,1]];
const can=a=>a.find(x=>x)<0?a.map(v=>-v):a;
const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const inv=([a,b,c,d])=>[d,-b,-c,a];
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return Math.abs(a);}
function count(K,cap,unionCap,minN=1341){
 const census={},relativeRotations={},passing=[],minFailure={};let mapsTotal=0;
 (K%2?reflected:evenReflected)(K,cap,{shapes:true,onShape:({size,A})=>{
  census[size]=(census[size]||0)+1;const U=[...new Map(A.flatMap(x=>marks.map(h=>{const y=can(mul(x,h));return [y.join(),y];}))).values()];
  if(U.length!==size)throw Error('wrong right neighborhood');const b=unionCap-size;if(b<0)return;if(b>=K)throw Error('no guaranteed anchor');
  const options=new Map();for(const x of A.slice(0,b+1))for(const y of U){const t=can(mul(y,inv(x)));options.set(t.join(),t);}
  mapsTotal+=options.size;
  for(const H of options.values()){const tr=Math.abs(H[0]+H[3]);if(tr&&tr<minN)continue;relativeRotations[size]=(relativeRotations[size]||0)+1;let misses=0;
   for(const x of A){const z=mul(H,x);const hit=U.some(y=>[1,-1].some(s=>{let g=tr;for(let j=0;j<4;j++){g=gcd(g,z[j]-s*y[j]);if(g&&g<minN)return false;}return true;}));
    if(!hit&&++misses>b)break;
   }minFailure[size]=Math.min(minFailure[size]??K,misses);
   if(misses<=b)passing.push({size,misses,A,H});
  }
 }});
 return {K,cap,unionCap,minN,census,relativeRotations,mapsTotal,minimumTruncatedMisses:minFailure,passing};
}
module.exports={count};
