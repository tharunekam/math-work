function verifyRankTwoTilts() {
  const abs=x=>x<0n?-x:x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a||1n;}
  function rat(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
  const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), neg=a=>[-a[0],a[1]], sub=(a,b)=>add(a,neg(b));
  const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]), div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]), pow=(a,n)=>[a[0]**BigInt(n),a[1]**BigInt(n)];
  const O=rat(0),I=rat(1),sgn=a=>a[0]===0n?0:a[0]>0n?1:-1;
  const polyMul=(a,b)=>{const o=Array(a.length+b.length-1).fill(O);a.forEach((v,i)=>b.forEach((w,j)=>o[i+j]=add(o[i+j],mul(v,w))));return o;};
  const derivative=a=>a.slice(1).map((v,i)=>mul(v,rat(i+1)));
  const tilts=[rat(-100),rat(-8),rat(-1),rat(0),rat(1,4),rat(4,5),rat(99,100)];
  const output={rectangles:0,tilts:tilts.length,orders:24,exact_cumulants:0,increment_identities:0,strictly_decreasing_tests:0,baseline_classification_tests:0};
  for(let m=2;m<=15;m++)for(let n=m;n<=15;n++){
    ++output.rectangles;
    const d=[rat(m-2,m),rat(n-2,n)],lambda=rat(m*n,2);
    for(const x of tilts){
      const y=sub(I,x),t=mul(lambda,x),scale=mul(lambda,y);
      // Direct logarithmic derivative of the rational law in physical coordinates at t.
      const linear=rate=>[sub(rate,t),neg(scale)];
      const P=linear(rat(m*n));
      const Q=[lambda,rat((m-1)*n),rat(m*(n-1))].reduce((a,p)=>polyMul(a,linear(p)),[I]);
      const num1=polyMul(derivative(P),Q),num2=polyMul(P,derivative(Q)),den=polyMul(P,Q);
      const num=Array.from({length:Math.max(num1.length,num2.length)},(_,j)=>sub(num1[j]||O,num2[j]||O));
      const coeff=[];
      for(let k=0;k<24;k++){
        let acc=num[k]||O;
        for(let j=1;j<den.length&&j<=k;j++)acc=sub(acc,mul(den[j],coeff[k-j]));
        coeff.push(div(acc,den[0]));
      }
      const b=div(y,add(y,I)),u=d.map(h=>div(y,add(y,h)));
      for(let r=1;r<=24;r++){
        const expected=sub(add(I,add(pow(u[0],r),pow(u[1],r))),pow(b,r));
        if(sgn(sub(coeff[r-1],expected)))throw Error("physical-transform cumulant");
        ++output.exact_cumulants;if(r===24)continue;
        const delta=sub(coeff[r],coeff[r-1]);
        let classified=I;
        for(const h of d)classified=sub(classified,mul(h,pow(div(add(y,I),add(y,h)),r+1)));
        const ratio=div(delta,mul(pow(b,r),sub(I,b)));
        if(sgn(sub(ratio,classified)))throw Error("increment criterion");
        ++output.increment_identities;
        if(sgn(sub(add(d[0],d[1]),I))>=0){if(sgn(delta)!==-1)throw Error("global monotonicity");++output.strictly_decreasing_tests;}
        if(!sgn(x)){
          const type=(m===2&&n===2)?1:(m===2&&r===1)?1:-1;
          if(sgn(delta)!==type)throw Error("zero tilt trichotomy");++output.baseline_classification_tests;
        }
      }
    }
  }
  return output;
}
if(typeof module!=="undefined" && require.main===module)console.log(JSON.stringify(verifyRankTwoTilts(),null,2));
