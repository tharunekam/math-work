'use strict';
function fact(n){let f=1n;for(let j=1;j<=n;j++)f*=BigInt(j);return f;}
function choose(n,j){return j<0||j>n?0n:fact(n)/(fact(j)*fact(n-j));}
function count(t,h){return fact(t)**2n/(4n**BigInt(h)*fact(h)**2n*fact(t-2*h));}
// Return the coefficient after multiplying by 4^m(m!)², in a single eigenmode.
function tilted(t,m,lambda) {
 let sum=0n;const a=4n**BigInt(m)*fact(m)**2n;
 for(let h=0;2*h<=t && h<=m;h++) {
   let num=1n,den=1n;
   for(let j=0;j<m-h;j++){num*=BigInt(2*t+1+2*j);den*=2n*BigInt(j+1);}
   if(a*num%den)throw Error('unexpected denominator');
   sum+=count(t,h)*(a*num/den);
 }
 return sum*lambda**BigInt(2*m+t);
}
let checks=0;
for(let m=0;m<=12;m++)for(let a=0;a<=4;a++)for(let b=0;a+b<=4;b++){
 let actual=0n,predicted=0n;
 for(let j=0;j<=m;j++){
   const weight=choose(m,j)**2n;
   actual+=weight*fact(2*j+a)*fact(2*(m-j)+b)*2n**BigInt(2*(m-j)+b);
   predicted+=weight*tilted(a,j,1n)*tilted(b,m-j,2n);
 }
 if(actual!==predicted)throw Error('tilted Wick coefficient');
 checks++;
}
console.log(JSON.stringify({checks,quadraticPowerThrough:12,siteDegreeThrough:4,eigenvalues:[1,2]}));
