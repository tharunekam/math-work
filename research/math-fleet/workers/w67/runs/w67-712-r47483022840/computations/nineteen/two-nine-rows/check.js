'use strict';
function assert(x){if(!x)throw Error('failed exact check');}
const cases=[];
for(let T=0;T<=2;T++){const U=2-T;
 for(let O=9-T;O<=9;O++)for(let R=9-U;R<=9;R++)for(let q=0;q<=T;q++){
  assert(O>q);assert(O+R-1>9);cases.push([T,U,O,R,q]);}}
function nineHistogram(k){const us=[-3,-2,-1,0,1,2,3],hist=Array(7).fill(0),out=[];
 function run(i,n,total,cost){if(i===us.length){if(n===19&&total===11&&cost===k&&hist.at(-1)>=2)out.push(hist.slice());return;}
 const v=us[i];for(let a=0;a<=19-n&&cost+a*v*(v-1)/2<=k;a++){hist[i]=a;run(i+1,n+a,total+a*v,cost+a*v*(v-1)/2);}hist[i]=0;}
 run(0,0,0,0);return out;}
const rows=Array.from({length:7},(_,k)=>nineHistogram(k));assert(rows.slice(0,6).every(x=>!x.length));assert(JSON.stringify(rows[6])==='[[0,0,0,12,5,0,2]]');
console.log(JSON.stringify({sizeTriples:cases.length,minimumMissingIfSecondRowTargetsCentre:Math.min(...cases.map(z=>z[2]-z[4])),minimumUnionAfterExcludingSecondCentre:Math.min(...cases.map(z=>z[2]+z[3]-1)),remainingTwoNineHistogramsBeforeTheorem:rows.flat()},null,2));
