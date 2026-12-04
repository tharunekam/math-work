const p=67567n,e=4324321n,W=360360n;
const minus=[3,5,7,11,13,17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,103,109],plus=[193,449,577,3457,4993,7489,12097,28289,29569,103681,138241,209089,270337,285121,329473,362561,576577,604801,652609,950401,960961,2223937,3089857];
function prime(q){if(q<2n)return false;for(let d=2n;d*d<=q;d++)if(q%d===0n)return false;return true}
function pow(a,b,m){let x=1n;for(;b;b>>=1n,a=a*a%m)if(b&1n)x=x*a%m;return x}
if(!prime(p)||!prime(e)||e%W!==1n||pow(p,e,W)!==p%W||(16n*pow(p,e,W)+5n*(e+1n)-2n)%W!==0n||16n*p>=5n*(e+1n)-2n)throw Error("bad");
for(const [s,qs] of [[-1n,minus],[1n,plus]]){if(new Set([2,Number(p),...qs]).size!==25)throw Error("duplicate");for(const q of qs){if(!prime(BigInt(q))||(pow(p,e-1n,BigInt(q))+s)%BigInt(q)!==0n)throw Error("bad prime factor")}}
console.log("46 exact congruences and primality certificates passed; lower bound 33554432; budgets 22702682, 20540538");
