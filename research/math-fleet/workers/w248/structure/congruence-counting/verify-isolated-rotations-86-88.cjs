'use strict';
const {evenReflected,reflected}=require('./reflected-odd-terminal.cjs');
function isolated(K,given){
 const m=2*K+2,cap=m-9,all=given||(K%2?reflected:evenReflected)(K,cap,{shapes:true}).shapes;
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],inv=([a,b,c,d])=>[d,-b,-c,a];
 const canon=a=>a.find(v=>v)<0?a.map(w=>-w):a;
 const gcd=(a,b)=>{let x=Math.abs(a),y=Math.abs(b);while(y)[x,y]=[y,x%y];return x;};
 function congruent(a,b){for(const sign of [1,-1]){let g=0;for(let i=0;i<4;i++){g=gcd(g,a[i]-sign*b[i]);if(g>0&&g<1341)break;}if(g===0||g>=1341)return true;}return false;}
 const marks=[[1,0,0,1],[0,1,-1,0],[1,1,0,1],[1,-1,0,1]],costs={};let candidateCount=0,rotationCandidates=0,passing=0;
 for(const {A,size} of all){const b=m-9-size;if(b<0||A.length!==K)throw Error('isolated budget');
  const N=[...new Map(A.flatMap(x=>marks.map(u=>{const a=canon(mul(x,u));return [a.join(),a];}))).values()];if(N.length!==size)throw Error('closed chart');
  const maps=new Map();for(const x of A.slice(0,b+1))for(const y of N){const z=canon(mul(y,inv(x)));maps.set(z.join(),z);}
  costs[size]=(costs[size]||0)+1;candidateCount+=maps.size;
  for(const h of maps.values()){const tr=Math.abs(h[0]+h[3]);if(tr&&tr<1341)continue;rotationCandidates++;
   let misses=0;for(const x of A){const u=mul(h,x);if(!N.some(v=>congruent(u,v))&&++misses>b)break;}
   if(misses<=b)passing++;}
 }
 if(passing||!((K===42&&costs[76]===96&&costs[77]===48&&all.length===144)||(K===43&&costs[78]===24&&all.length===24)))throw Error('isolated orientation survives '+K);
 return {K,cap,costs,all:all.length,candidateCount,rotationCandidates,passing};
}
if(require.main===module)console.log(JSON.stringify([isolated(42),isolated(43)]));module.exports={isolated};
