'use strict';
const base=7620000000n,t=76n,M=10,scale=10n**24n,ceil=(a,b)=>(a+b-1n)/b;
const bpow=[1n];for(let j=0;j<=45;j++)bpow.push(bpow.at(-1)*base);
function census(){
 let sum=0n;
 function block(s,a,b,c,d,L){if(s===4){const f=a*a+b*b+c*c+d*d;sum+=ceil(scale*f**38n,bpow[L]);return;}
 for(let j=1;j<=M;j++){const k=BigInt(j);block(s+1,k*a+b,a,k*c+d,c,L+j+1);}}
 block(0,1n,0n,0n,1n,0);
 let short=0n;for(let j=1;j<=M;j++)short+=ceil(scale*BigInt(j+1)**t,bpow[j+1]);
 // The remaining scalar terms (k+1)^76 / base^(k+1) have ratio <=1/2.
 if(2n*13n**76n>base*12n**76n)throw Error('tail ratio');
 const tail=ceil(2n*scale*12n**76n,bpow[12]),scalar=short+tail;
 // Union bound over which one of the four digits is outside [1,10].
 const excess=ceil(4n*tail*scalar**3n,scale**3n);
 if(sum+excess>=scale)throw Error('matrix pressure');
 return {truncated:sum.toString(),scalar:scalar.toString(),tail:tail.toString(),upper:(sum+excess).toString(),scale:scale.toString()};
}
function powerBound(){
 // The first 101 positive terms of exp(227541/10000), in one denominator.
 const a=227541n,b=10000n,K=100n;
 let fact=1n;for(let k=1n;k<=K;k++)fact*=k;
 let term=fact*b**K,sum=term;for(let j=1n;j<=K;j++){term=term*a/(b*j);sum+=term;}
 if(sum<=base*fact*b**K)throw Error('pressure exponent');
 if(6724n*227541n>=152999n*10000n)throw Error('exceptional count at 6.724');
 if(6720n*227541n>=152910n*10000n)throw Error('exceptional count at 6.72');
}
powerBound();console.log(JSON.stringify(census()));
