"use strict";

// Exact rational enclosure using the binomial series of (1-x^2+x^4)^(-1/2).
// Each integrated term is positive; x^2(1-x^2) <= 1/4 bounds the tail.
function gcd(a,b) {while(b) [a,b]=[b,a%b];return a<0n ? -a : a;}
function q(a,b=1n) {const g=gcd(a,b);return [a/g,b/g];}
function add(a,b) {return q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);}
function sub(a,b) {return add(a,[-b[0],b[1]]);}
function mul(a,b) {return q(a[0]*b[0],a[1]*b[1]);}
function lt(a,b) {return a[0]*b[1]<b[0]*a[1];}
function sq(a) {return mul(a,a);}
function format(n,digits) {
  const scale=10n**BigInt(digits);
  const x=n[0]*scale/n[1];
  return (x/scale)+"."+(x%scale).toString().padStart(digits,"0");
}
const terms=48;
let sum=q(0n), central=q(1n), fact=1n;
for(let j=0;j<=terms;j++) {
  if(j) {central=mul(central,q(BigInt(2*j-1),BigInt(2*j))); fact*=BigInt(j);}
  let den=1n;
  for(let k=0;k<=j;k++) den*=BigInt(2*j+2*k+1);
  const beta=q(2n**BigInt(j)*fact,den);
  sum=add(sum,mul(central,beta));
}
const high=add(sum,q(1n,3n*4n**BigInt(terms)));
const lower=mul(q(4n,3n),sq(sum)), upper=mul(q(4n,3n),sq(high));
if(!lt(q(1544n,1000n),lower)) throw Error("constant lower bound");
if(!lt(sq(q(76n,25n)),mul(q(8n),sq(q(113n,105n))))) throw Error("J lower bound");
const unitU=mul(q(29n),q(56n,81n)), middleU=mul(q(30n),q(56n,81n));
function separates(U,D) {
  return lt(mul(D,add(mul(q(2n),U),q(1n))),sub(mul(q(3n),U),q(19n)));
}
if(!separates(unitU,q(1n)) || !separates(middleU,q(101n,100n))) throw Error("finite shells");
const U=q(270n);
const d3=mul(q(3n,2n),mul(add(mul(q(2n),U),q(1n)),add(mul(q(3n),U),q(1n))));
if(!lt(d3,sq(sub(mul(q(76n,25n),U),q(9n))))) throw Error("3/2 horizon");
if(!lt(q(3111n,50n),mul(q(2n),mul(q(151n,625n),U)))) throw Error("quadratic monotonicity");
const digits=26, scale=10n**BigInt(digits);
const roundedUpper=q((upper[0]*scale+upper[1]-1n)/upper[1],scale);
const result={terms:terms+1,lower:format(lower,digits),upper:format(roundedUpper,digits),
  horizonExponents:[67,69,809],certified:true};
if(typeof console!=="undefined")console.log(JSON.stringify(result));
