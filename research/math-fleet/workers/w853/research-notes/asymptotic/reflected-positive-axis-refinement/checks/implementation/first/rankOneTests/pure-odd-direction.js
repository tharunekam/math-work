'use strict';
function pureOddDirection(n,lambda,rowSquare,scale=10n**24n) {
 const m=Math.floor(n/2), out=Array(n+1).fill(0n);
 if(!Number.isSafeInteger(n)||n<2||!Array.isArray(lambda)||!Array.isArray(rowSquare)||scale<1n)throw Error('rank-one input');
 const [ln,ld]=lambda,[sn,sd]=rowSquare;
 if(ld<=0n||sd<=0n||sn<0n)throw Error('negative norm limit');
 if(ln<=0n)return out;
 function choose(a,b){if(b<0||b>a)return 0n;let p=1n;for(let t=1;t<=b;t++)p=p*BigInt(a-t+1)/BigInt(t);return p;}
 // c bounds the squared coordinates. Use integer mass total denominator 2*D.
 let C=sn*ld*ld,D=sd*BigInt(n)*ln*ln;
 if(2n*BigInt(m)*C<D){C=1n;D=2n*BigInt(m);}
 if(2n*C>D){C=1n;D=2n;}
 const count=Number(D/(2n*C)), remainder=D-2n*C*BigInt(count);
 if(count<1||count>m)throw Error('invalid coordinate capacity');
 const I=BigInt(n);
 for(let j=1;j<=count+(remainder>0n?1:0);j++){const k=2*j;if(k>n)break;
 // e_j at (c,...,c,1/2-count*c,0,...,0).
 const en=choose(count,j)*(2n*C)**BigInt(j)+choose(count,j-1)*(2n*C)**BigInt(j-1)*remainder;
 const ed=(2n*D)**BigInt(j);
 out[k]=scale*(I*ln)**BigInt(k)*en*en/(ld**BigInt(k)*choose(n,k)*ed*ed);
 }
 return out;
}
module.exports={pureOddDirection};
