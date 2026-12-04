#!/usr/bin/env node
"use strict";
// Argument: moment JSON blob f5d5c8a92b6d77f076551c2e32d08b82577f3759.
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}

function verifyMultiplier(data){
 const a=data.weights.map(BigInt), D=BigInt(data.weights_denominator), B=BigInt(data.denominator);
 const ix=Array.from({length:16},(_,i)=>i),M=ix.map(()=>ix.map(()=>0n));let n=0;
 for(const i of ix)for(let j=i;j<16;j++)M[i][j]=M[j][i]=BigInt(data.M_upper_triangle_row_order[n++]);
 const I=53895,pivot=6,c=ix.map(i=>i===pivot?3n:((I>>i)&1)?5n:0n);
 if(n!==136||data.M_upper_triangle_row_order.length!==n||a.reduce((x,y)=>x+y,0n)!==D)throw Error("input shape");
 const mass=ix.reduce((s,i)=>s+c[i]*a[i],0n),Q=ix.reduce((s,i)=>s+ix.reduce((v,j)=>v+(literalAdj(i,j)?c[i]*c[j]*M[i][j]:0n),0n),0n);
 if(2n*mass<=5n*D||25n*Q>=25n*B)throw Error("no strict lifted cut");
 return{base_mask:I,pivot,coefficient:"3/5",mass:[String(mass),String(5n*D)],energy:[String(Q),String(25n*B)],violated:true,
 scope:"This disproves only the displayed M at its displayed mean, not feasibility of every M at that mean."};
}
if(typeof require!=="undefined"&&require.main===module){console.log(JSON.stringify(verifyMultiplier(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));}
