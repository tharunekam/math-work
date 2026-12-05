// F_(2^15) with polynomial X^15+X+1. The denominator 7 divides its group order.
const q=32, M=q**3-1, modulus=0x8003, P=2**21, shift=2006;
function mul(a,b) {
  let z=0;
  while(b) {if(b&1) z^=a; b>>>=1; a<<=1; if(a&0x8000) a^=modulus;}
  return z;
}
function power(a,n) {
  let z=1;
  while(n) {if(n%2) z=mul(z,a); n=Math.floor(n/2); a=mul(a,a);}
  return z;
}
function gcd(a,b) {while(b) [a,b]=[b,a%b];return a;}
const mod=n=>((n%M)+M)%M;
const logs=new Map();
let z=1;
for(let k=0;k<M;k++) {
  if(logs.has(z)) throw Error('primitive binary polynomial check failed');
  logs.set(z,k); z=mul(z,2);
}
if(z!==1 || logs.size!==M || logs.has(0)) throw Error('bad field');
const index=q*q+q+1, e=power(2,index/7), qgenerator=power(2,index);
if(mod((P-1)*shift+(P-1)/7)!==0) throw Error('incorrect modular center');
const phases=[];
for(let r=0;r<21;r+=3) {
  const a0=(2**r-1)/7, n=mod(a0-shift), g=gcd(n,M);
  let s=1, y, b;
  for(let i=0;i<q-1;++i,s=mul(s,qgenerator)) {
    y=mul(s,e); b=1^y;
    if(gcd(logs.get(b),M)===g) break;
  }
  if(gcd(logs.get(b),M)!==g) throw Error('missing prescribed order');
  let u=0;
  for(;u<M;u++) if(gcd(u,M)===1 && mod(n*u)===logs.get(b)) break;
  if(u===M) throw Error('primitive lift failed');
  const x=power(2,u), inverseY=power(y,M-1), exponents=[];
  for(let j=0;j<8;++j) {
    const a=((1n<<BigInt(r+21*j))-1n)/7n;
    const residue=Number(a%BigInt(M)); exponents.push(residue);
    const coord=mul(power(x,mod(residue-shift))^1,inverseY);
    if(power(coord,q)!==coord) throw Error('point outside the affine field line');
  }
  phases.push({r,gcd:g,baseLog:u,pointLog:logs.get(b),exponents});
}
console.log(JSON.stringify({command:'node verify_bose_denominator_phases.mjs',q,M,modulusHex:modulus.toString(16),shift,phases},null,2));
