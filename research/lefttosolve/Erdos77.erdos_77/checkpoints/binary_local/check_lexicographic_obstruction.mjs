const V = (a,b) => {
  const U = n => (n-1)*(n-2)/2;
  const f = n => Math.max(n-3,0);
  return a*b+(a-1)*(b-1)+(b-1)*f(a)+(a-1)*f(b)+U(a)*U(b);
};
function indices(limits,f,ix=[]) {
  if (ix.length===limits.length) {f(ix);return;}
  for(let z=0;z<=limits[ix.length];z++)indices(limits,f,[...ix,z]);
}
function certificates() {
  const records=[];
  for(let mask=0;mask<16;mask++) {
    const degrees=Array.from({length:4},(_,i)=>mask&(1<<i)?2:0);
    const coeffs=[];
    indices(degrees,alpha=>{
      let sum=0;
      indices(alpha,z=>{
        let pow=0,binom=1;
        for(let i=0;i<4;i++) {pow+=alpha[i]-z[i];if(alpha[i]===2 && z[i]===1)binom*=2;}
        const [a,b,c,d]=z.map((v,i)=>degrees[i]?3+v:2);
        sum+=(pow%2?-1:1)*binom*(V(a*c,b*d)-V(a,b)*V(c,d));
      });
      if(!Number.isSafeInteger(sum) || sum<=0)throw Error('coefficient');
      coeffs.push(sum);
    });
    records.push({mask,indices:degrees.map(x=>x?'at least 3':'exactly 2'),count:coeffs.length,minimum:Math.min(...coeffs),maximum:Math.max(...coeffs),forward_differences:coeffs});
  }
  return records;
}

console.log(JSON.stringify(certificates(),null,2));
