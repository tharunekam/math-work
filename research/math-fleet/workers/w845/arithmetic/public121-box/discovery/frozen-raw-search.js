"use strict";
function signRows(words,H){return words.map((w,i)=>[1,...Array.from(w.slice(0,Math.floor(H/(i+1))),c=>c==="+"?1:-1)]);}
function product(rows,H,skip=-1){let a=Array(H+1).fill(0);a[0]=1;for(let i=0;i<rows.length;i++){if(i===skip)continue;const b=a.slice();for(let j=1;j<rows[i].length&&(i+1)*j<=H;j++){let d=(i+1)*j;for(let k=d;k<=H;k++)b[k]+=rows[i][j]*a[k-d];}a=b;}return a;}
module.exports={product,signRows};