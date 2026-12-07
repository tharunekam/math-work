'use strict';
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
function powm(a,e,m){let r=1n;while(e){if(e%2n)r=r*a%m;a=a*a%m;e/=2n}return r}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
const r=powm(3n,C-1n,C),g=gcd(C,r-1n);
if(C%3n!==2n || g!==1n || powm(2n,C-1n,C)!==1n) throw Error('unexpected residue');
console.log(JSON.stringify({modulus:C.toString(),base:3,residue:r.toString(),gcd:g.toString()}));
