// Rational points on the unit circle with exact rational chord 10/13.
// Multiplication by 169 clears every denominator before squaring.
function replay() {
  let cases=0,nonreal=0,zeroweights=0,nontrivial=0;
  for(let n=0;n<=6;n++){
    for(let f=0;f<3**n;f++)for(let p=0;p<3**n;p++){
      let a=f,b=p,re=0,im=0,sg=0,error=0,zero=false;
      for(let j=0;j<n;j++){const w=(a%3)-1,h=(b%3)-1;a=Math.floor(a/3);b=Math.floor(b/3);
        re+=w*(h===0?169:119);im+=w*h*120;sg+=w;error+=Math.abs(w)*(h===0?0:130);if(!w)zero=true;}
      const squared=re*re+im*im,r=169*Math.abs(sg)+error;
      if(squared>r*r||r>169*Math.abs(sg)+130*n)throw Error('weighted diameter');
      cases++;if(im!==0)nonreal++;if(zero)zeroweights++;if(squared>169**2*sg**2)nontrivial++;
    }
  }
  return {cases,nonreal,zeroweights,nontrivial};
}
console.log(JSON.stringify(replay()));
