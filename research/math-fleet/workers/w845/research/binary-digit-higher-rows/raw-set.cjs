'use strict';
function rawSet(free,H){const chars=new Set(free);const rows=Array.from({length:10},()=>new Int8Array(H+1)),products=Array.from({length:10},()=>new Int32Array(H+1));for(let k=1;k<=9;k++)rows[k][0]=products[k][0]=1;const ws=Array.from({length:H+1},(_,n)=>[2,3,4,5,6,7,8,9].filter(k=>n%k===0));const counts=Array(H+1).fill(0);counts[0]=1;let maximum=0,states=0;
 function step(n){if(n>H)return;states++;const base=new Int32Array(10);for(let k=2;k<=9;k++){let v=base[k-1];for(let j=1;j*k<n;j++)v+=rows[k][j]*products[k-1][n-j*k];base[k]=v}let fix=base[9];for(let j=1;j<n;j++)fix+=rows[1][j]*products[9][n-j];const list=ws[n];
 function choose(z,add){if(Math.abs(fix+add)>list.length-z+2)return;if(z<list.length){const k=list[z],j=n/k,b=j&-j;if(!chars.has(k)&&j!==b){const t=rows[k][j-b]*rows[k][b];rows[k][j]=t;choose(z+1,add+t)}else for(const t of [-1,1]){rows[k][j]=t;choose(z+1,add+t)}return}
 let s=0;for(let k=2;k<=9;k++){if(n%k===0)s+=rows[k][n/k];products[k][n]=base[k]+s}
 for(const t of [-1,1])if(Math.abs(t+fix+add)<=1){rows[1][n]=t;maximum=Math.max(maximum,n);counts[n]++;if(!Number.isSafeInteger(counts[n]))throw Error('integer overflow');step(n+1)}
 }choose(0,0);
 }step(1);return{free,horizon:H,states,maximum,counts:counts.slice(0,maximum+2)}}
module.exports={rawSet};
