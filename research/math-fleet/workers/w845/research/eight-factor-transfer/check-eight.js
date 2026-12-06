"use strict";
const fs=require("node:fs"),q=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),T=q.period;
if(!Number.isSafeInteger(T)||T<1||q.first_period.length!==T||q.product_period.length!==T||/[^+-]/.test(q.first_period)||/[^+0-]/.test(q.product_period)||q.first_period[0]!=="+"||q.product_period[0]!=="+")throw Error("invalid input");
if(q.geometric_sign_by_weight_2_through_8.length!==7||q.geometric_sign_by_weight_2_through_8.some(v=>v!==1&&v!==-1))throw Error("geometric signs");
let a=Array.from(q.product_period,c=>c==="+"?1n:c==="-"?-1n:0n);
for(let w=2;w<=8;w++){const s=BigInt(q.geometric_sign_by_weight_2_through_8[w-2]),b=[...a,...Array(w).fill(0n)];for(let n=0;n<a.length;n++)b[n+w]-=s*a[n];a=b;}
for(let i=0;i<a.length;i++){let need=i>=T?0n:q.first_period[i]==="+"?1n:-1n;if(a[i]!==need)throw Error("polynomial coefficient "+i);}
console.log(JSON.stringify({period:T,checked:a.length,counts:["-","0","+"].map(c=>q.product_period.split(c).length-1)}));
