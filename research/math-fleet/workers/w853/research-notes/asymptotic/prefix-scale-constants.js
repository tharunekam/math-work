"use strict";
const passed=[];
function chk(name,b){if(!b)throw Error(name);passed.push(name);}
const pow=(a,b)=>BigInt(a)**BigInt(b);
chk("minimum scales from exp(1/10)", (10n**6n*3n*100n>4n*67n*1105172n)&&(8n*100n*1105172n<3n*295n*10n**6n));
// For x=1/10 the tail after term 10 is less than one unit over 10^10 times 10!.
const expUpper10Num=Array.from({length:11},(_,i)=>{let f=1n;for(let k=2;k<=i;k++)f*=BigInt(k);return pow(10,10-i)*3628800n/f;}).reduce((a,b)=>a+b);
chk("exp(1/10) < 1.105172",expUpper10Num*1000000n+1000000n<1105172n*3628800n*pow(10,10));
chk("prefix coefficient",pow(656,3)*32n>9n*pow(1000,3));
const N=2n**24n;
chk("overlap",67n**2n*(N*N-4n)*20n>8n*100n**2n*N*N);
function radicandBound(n,limit,D){const m=295n,base=100n;
  chk("adjacent denominator at "+n,2n*pow(m,4)*30n*pow(100000,2)<pow(base,4)*n*pow(limit,2));
  chk("adjacent scale at "+n,3n*pow(m,3)*100000n<BigInt(D)*pow(base,3)*(100000n-BigInt(limit)));}
radicandBound(N,1646,79);radicandBound(2n**26n,823,78);
const u=148n,den=1000000n;
chk("fractional displacement power",(30n**2n)*pow(den,3)<N**2n*pow(u,3));
chk("continuation derivative",41n*(295n*79n*30n*100n*1000n*den+2n*295n**2n*656n*u*N)*1000n<87n*100n**2n*1000n*den*N);
const n=2n**17n;
chk("natural overlap",9n*100n*(n*n-4n)>7n*128n*n*n);
chk("Gaussian remainder",64n**2n*256n<2n*63n*(63n*256n-64n));
chk("good coefficient",(2n*63n**2n*100n+64n**2n*93n*256n)*1000n<969n*256n*63n**2n*100n);
chk("good determinant",pow(100000,50)*pow(2,93)<pow(9883,50)*pow(7,93));
chk("bad determinant",pow(100,100)<pow(7,100)*pow(18,93));
chk("bad Gaussian radius scale",100n<15n*7n);
chk("bad maximum exponent",n>34n*3840n);
chk("bad radius exponent",n*9n>=9n*2n*256n**2n);
chk("bad maximum and radius below .1",10n*(18n*n*pow(5,34)*pow(13,9)+18n*pow(5,9)*pow(13,34))<pow(13,43));
console.log(JSON.stringify({result:"pass",checks:passed},null,2));
