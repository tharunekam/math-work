'use strict';
// Integral square obstructions and the exact ramified Kummer group multiplication.
const m=(x,n)=>(x%n+n)%n;
let scans=0;
for(const n of [9n,27n,81n,243n]){
 for(let a=0n;a<n;a++)for(let b=0n;b<n;b++){
  if(m(2n*a*b,n)===0n&&m(a*a-b*b,n)===3n)throw Error('square of three in Gaussian residue quotient');
  scans++;
 }
}
const add=(z,w)=>[z[0]+w[0],z[1]+w[1]],mul=(z,w)=>[z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]];
const zero=()=>[0n,0n],one=()=>[1n,0n],I=[0n,1n],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const times=(a,b)=>{let c=Array.from({length:4},zero);for(let i=0;i<4;i++)for(let j=0;j<4;j++){let k=i+j,s=mul(a[i],b[j]);if(k>=4){k-=4;s=mul([3n,0n],s);}c[k]=add(c[k],s);}return c;};
const ipow=k=>Array.from({length:k}).reduce(v=>mul(v,I),one());
const sigma=a=>a.map((z,k)=>mul(z,ipow(k)));
let tested=0;
for(let n=-4;n<=4;n++)for(let j=-3;j<=3;j++){const a=[[BigInt(n),1n],[1n,BigInt(j)],[2n,-3n],[4n,BigInt(n*j)]],b=a.slice().reverse();let l=sigma(times(a,b)),r=times(sigma(a),sigma(b));if(!l.every((v,i)=>eq(v,r[i])))throw Error('not automorphism');if(!sigma(sigma(sigma(sigma(a)))).every((v,i)=>eq(v,a[i])))throw Error('order');tested++;}
console.log(JSON.stringify({squareTestsInGaussianResidues:scans,kummerMultiplicationTests:tested,base:'Q3(i)',radicand:3,quarticCharacterOrder:4}));
