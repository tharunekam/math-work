'use strict';
function fact(n){let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f;}
function rising(d,n){return fact(d+n-1)/fact(d-1);}
function elementary(weights){
 const f=[1n];for(const w of weights){f.push(0n);for(let i=f.length-1;i;i--)f[i]+=w*f[i-1];}
 return f;
}
function moment(d,base){return elementary(base).reduce((r,x,i)=>r+rising(d,i)*x,0n);}
function polynomial(d,base,marks){
 let total=0;let rows=[[1n]];
 for(const [v,w] of marks){total+=v;rows=rows.map(r=>[...r,...Array(v).fill(0n)]);rows.push(Array(total+1).fill(0n));
  for(let k=rows.length-1;k;k--)for(let g=v;g<=total;g++)rows[k][g]+=w*rows[k-1][g-v];
 }
 const out=Array(total+1).fill(0n);
 for(let k=0;k<rows.length;k++){const mult=rising(d,k)*moment(d+k,base);for(let g=0;g<=total;g++)out[g]+=mult*rows[k][g];}
 return out;
}
function verify(){
 let seed=183323;function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>9)%n;}
 const out={samples:0,strictComparisons:0,primePowerRows:0,tiedRows:0,modulusBeyondPrime:0,ternaryRows:0,ternaryPolynomialInstances:0,ternaryShapeChecks:0};
 function sample(n){let a=[],seen=new Set();while(a.length<n){const v=1+next(6),e=1+next(16),key=v+':'+e;if(seen.has(key))continue;seen.add(key);a.push([v,1n<<BigInt(e)]);}
  return a.sort((x,y)=>y[0]-x[0]);}
 function weightSum(L,n){return L.slice(0,Math.max(n,0)).reduce((z,x)=>z+x[0],0);}
 function compare(d,A,B,P,Q){
  for(let r=1;r<=A.length;r++){const g=weightSum(A,r);if(g<=weightSum(B,r+(d===1?-2:2)))continue;out.strictComparisons++;
   const v=A[r-1][0],hi=A.filter(x=>x[0]>v),tie=A.filter(x=>x[0]===v),t=r-hi.length;
   const h=hi.reduce((z,x)=>z*x[1],1n)*elementary(tie.map(x=>x[1]))[t],f=rising(d,r);
   let m=r+d;while(m%2===0)m/=2;for(let p=3;p<=m;p+=2){if(m%p)continue;let power=1n;while(m%p===0){m/=p;power*=BigInt(p);}
    let unit=f,modulus=power;while(unit%BigInt(p)===0n){unit/=BigInt(p);modulus*=BigInt(p);}
    if(((P[g]||0n)-(Q[g]||0n)-f*h)%modulus!==0n)throw Error('truncation');
    out.primePowerRows++;if(t<tie.length)out.tiedRows++;if(power>BigInt(p))out.modulusBeyondPrime++;
   }
  }
 }
 for(let z=0;z<512;z++){
  const A=sample(3+next(10)),B=sample(1+next(11)),C=[...new Set(sample(next(5)).map(x=>x[1]))],F=[...new Set(sample(next(5)).map(x=>x[1]))];
  if(z%8===0){A.length=0;for(const v of [1,2,5]){const e=1+next(7);for(let d=0;d<3;d++)A.push([v,1n<<BigInt(e+2*d)]);}A.sort((x,y)=>y[0]-x[0]);C.length=0;F.length=0;}
  const L=polynomial(1,C,A),R=polynomial(3,F,B);compare(1,A,B,L,R);compare(3,B,A,R,L);out.samples++;
  const p=Array(7).fill(0n),counts=Array(7).fill(0n);for(const [v,w] of A){p[v]+=w;counts[v]++;}
  const c=moment(2,C)%3n,sq=Array(13).fill(0n);for(let i=0;i<7;i++)for(let j=0;j<7;j++)sq[i+j]+=p[i]*p[j];
  for(let g=1;g<Math.max(13,L.length,R.length);g++){
   const n=g%2===0?(counts[g/2]||0n):0n;
   if(((L[g]||0n)-(R[g]||0n)-(sq[g]||0n)-c*(p[g]||0n)+n)%3n!==0n)throw Error('ternary moment');out.ternaryRows++;
  }
  if(L.slice(1).every(x=>x%3n===0n)){
   out.ternaryPolynomialInstances++;const t=p.slice();t[0]=-c;
   const parity=[...new Set(t.flatMap((x,i)=>x%3n===0n?[]:[i%2]))];if(parity.length>1)throw Error('mixed parity');
   const h=parity[0]||0,U=[];for(let i=h;i<t.length;i+=2)U.push(t[i]);
   for(let g=0;g<9;g++){let expected=0n;for(let i=0;i<U.length;i++){const j=g-h-i;if(j>=0&&j<U.length)expected+=U[i]*U[j];}
    if((expected-(counts[g]||0n)-(g===0?c*c:0n))%3n!==0n)throw Error('multiplicity square');out.ternaryShapeChecks++;}
  }
 }
 return out;
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
