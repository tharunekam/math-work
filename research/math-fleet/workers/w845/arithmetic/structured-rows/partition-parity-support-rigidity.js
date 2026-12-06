'use strict';
// Recompute the 45-coefficient cyclic annihilator and a rank-44 minor.
// All arrays below are ordinary polynomial coefficients, least degree first.
const T=10080,p=new Uint8Array(T),zeroDegrees=[2,8,9,11,13,17,18,20,21,22,24,28,29,30,32,33,34,37,38,39,40,41,42,43,44,47,50,51,52,54,56,57,59,61,62,63,64,65,70,72,73,75,83,86];
p[0]=1;
for(let k=1;k<=9;k++)for(let n=k;n<T;n++)p[n]^=p[n-k];
let D=1n;for(let k=1;k<=9;k++)D^=D<<BigInt(k);
let xT=1n;for(let n=1;n<=T;n++){xT<<=1n;if(xT>>45n)xT^=D;}
if(xT!==1n)throw Error('D does not divide 1+X^T');
const pivots=new Map();
for(const n of zeroDegrees){
 if(p[n]!==0)throw Error('positive coordinate');
 let row=0n;for(let j=0;j<45&&j<=n;j++)if(p[n-j])row|=1n<<BigInt(j);
 if(row&1n)throw Error('constant candidate fails');
 while(row){const low=row&-row;if(!pivots.has(low)){pivots.set(low,row);break;}row^=pivots.get(low);}
}
if(pivots.size!==44)throw Error('rank failure');
console.log(JSON.stringify({T,degree:45,rank:pivots.size,minor:zeroDegrees,ones:p.reduce((a,b)=>a+b,0)}));