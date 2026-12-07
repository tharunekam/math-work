import assert from "node:assert/strict";
const den=[1,-3,1,0,-3,1,1],num=[2,2,2,2,0,-2,-4,-2],E=[],M=[],fib=[0n,1n];
for(let r=0;r<=1800;r++){let a=BigInt(num[r]??0);for(let j=1;j<=r&&j<den.length;j++)a-=BigInt(den[j])*E[r-j];E.push(a);M.push(a+(r?M[r-1]:0n));if(r>=2)fib.push(fib[r-1]+fib[r-2]);}
const rows=[];for(const [k,expected] of [[3,18],[4,26],[6,44],[8,61],[10,78],[12,95],[20,165],[50,424],[100,856],[200,1720]]){
 const n=10n**BigInt(k);let last=3;for(let r=4;r<=1800&&2n*BigInt(r)<n;r++){if(24n*M[r]>=4n*n*n*fib[r])break;last=r;}assert.equal(last,expected);rows.push([k,last]);
}
console.log(JSON.stringify({signed_initial_growth_prefix:rows}));
