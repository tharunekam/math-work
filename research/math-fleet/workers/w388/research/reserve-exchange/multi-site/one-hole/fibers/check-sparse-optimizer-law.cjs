'use strict';

function fact(n) {
  let v=1n;
  for (let i=2; i<=n; i++) v*=BigInt(i);
  return v;
}
function choose(n,j) { return fact(n)/(fact(j)*fact(n-j)); }
function allowedAssignments(r,h) {
  let v=0n;
  for (let j=0; j<=h; j++) {
    const term=choose(h,j)*fact(r+h-j)/fact(r);
    v+=j%2 ? -term : term;
  }
  return v;
}
function exactComponentLaw(sizes,r) {
  const q=sizes.length,n=r+q,coeff=[1n];
  for (const size of sizes) {
    coeff.push(0n);
    for(let j=coeff.length-1;j>0;j--) coeff[j]+=BigInt(size)*coeff[j-1];
  }
  const actual=[], independent=[];
  for(let j=0;j<=q;j++) {
    actual.push(coeff[q-j]*allowedAssignments(r,q-j));
    independent.push(coeff[q-j]*BigInt(n)**BigInt(q-j));
  }
  const z=actual.reduce((a,b)=>a+b,0n),zp=independent.reduce((a,b)=>a+b,0n);
  const directZp=sizes.reduce((a,s)=>a*BigInt(n*s+1),1n);
  if(zp!==directZp) throw Error('independent normalizer');
  const abs=x=>x<0n?-x:x;
  const tvNum=actual.reduce((a,v,j)=>a+abs(v*zp-independent[j]*z),0n);
  const tvDen=2n*z*zp;
  return {n,q,z:z.toString(),tvNum:tvNum.toString(),tvDen:tvDen.toString()};
}
function minEdges(k,q) {
  const small=Math.floor(k/q), high=k%q;
  return (q-high)*small*(small-1)/2+high*small*(small+1)/2;
}
function checkRounding() {
  let cases=0;
  for(let k=2;k<=80;k++) for(let t=0;t<=k*(k-1)/2;t++) {
    const a=Math.floor(2*t/k), den=(a+1)*(a+2), num=2*((a+1)*k-t);
    const q=Math.ceil(num/den);
    if(minEdges(k,q)>t || (q>1&&minEdges(k,q-1)<=t)) throw Error('Turan rounding');
    cases++;
  }
  return cases;
}
function run() {
  let cases=0,best={nTV_ppm:0};
  for(let q=1;q<=18;q++) for(let code=0;code<19;code++) for(const r of [1,2,3,5,10,25,60]){
    const sizes=Array.from({length:q},(_,i)=>1+(i*i+(code+3)*i+code)%11);
    const v=exactComponentLaw(sizes,r),num=BigInt(v.tvNum),den=BigInt(v.tvDen);
    if(BigInt(v.n)*num>80n*den)throw Error('finite TV bound');
    const ppm=Number(1000000n*BigInt(v.n)*num/den);
    if(ppm>best.nTV_ppm)best={nTV_ppm:ppm,k:sizes.reduce((a,b)=>a+b),q,r,sizes};
    cases++;
  }
  return {rounding_cells:checkRounding(),exact_distribution_cells:cases,
    maximum_observed_scaled_total_variation:best,
    examples:[exactComponentLaw([2,2,2,3,3],5),exactComponentLaw([1,1,1,1,1,1],1)]};
}
if(typeof module!=='undefined'&&require.main===module) console.log(JSON.stringify(run(),null,2));
