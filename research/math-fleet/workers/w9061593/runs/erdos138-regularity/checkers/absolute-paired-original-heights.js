'use strict';

function mod(t, p) {
  return ((t % p) + p) % p;
}
function inverse(t, p) {
  for (let i=1; i<p; i++) if (mod(t*i,p)===1) return i;
  throw new Error('coincident anchors');
}
function coefficients(left, right, s, t, p) {
  const inv=inverse(t-s,p);
  const C=mod((right[0]-left[0])*inv,p);
  const D=mod((right[1]-left[1])*inv,p);
  return [mod(left[0]-s*C,p),mod(left[1]-s*D,p),C,D];
}
function model(c,x,y,p) {
  return mod(c[0]+x*c[1]+y*c[2]+x*y*c[3],p);
}
function checkSparseOriginalMasks() {
  let masks=0,anchorPairs=0,modeledSites=0,outsideFinalChild=0;
  const p=11, H=3,W=4;
  for (let mask=0;mask<2**(H*W);mask++) {
    masks++;
    const marked=(x,y)=>Boolean(mask & 2**(W*x+y));
    const seed=[mod(mask+1,p),mod(3*mask-1,p),mod(5*mask+2,p),mod(2*mask+4,p)];
    const realF=(x,y)=>marked(x,y)?model(seed,x,y,p):mod(1+mask+7*x+3*y,p);
    for(let s=0;s<W;s++) for(let t=0;t<W;t++) if(s!==t){
      const rows=Array.from({length:H},(_,x)=>x).filter(x=>marked(x,s)&&marked(x,t));
      if(rows.length===0) continue;
      anchorPairs++;
      const sample=y=>[mod(seed[0]+y*seed[2],p),mod(seed[1]+y*seed[3],p)];
      const recovered=coefficients(sample(s),sample(t),s,t,p);
      for(const x of rows) for(let y=0;y<W;y++) if(marked(x,y)) {
        const first=realF(x,s),second=realF(x,t);
        const anchorInterpolant=mod(first+(y-s)*(second-first)*inverse(t-s,p),p);
        if(anchorInterpolant!==realF(x,y)||model(recovered,x,y,p)!==realF(x,y))
          throw new Error('actual interpolation mismatch');
        modeledSites++;if(y!==s&&y!==t)outsideFinalChild++;
      }
    }
  }
  return {masks,anchorPairs,modeledSites,outsideFinalChild};
}
function exhaustiveCoefficients() {
  let endpointFamilies=0,fieldEvaluations=0;
  for(const p of [2,3,5,7]) for(let s=0;s<p;s++) for(let t=0;t<p;t++) if(s!==t)
    for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++)for(let d=0;d<p;d++){
      const k=coefficients([a,b],[c,d],s,t,p);endpointFamilies++;
      for(let x=0;x<p;x++)for(let y=0;y<p;y++){
        const left=mod(a+x*b,p),right=mod(c+x*d,p);
        const actual=mod(left+(y-s)*(right-left)*inverse(t-s,p),p);
        if(model(k,x,y,p)!==actual)throw new Error('field mismatch');
        fieldEvaluations++;
      }
    }
  return {endpointFamilies,fieldEvaluations};
}
console.log(JSON.stringify({schema:1,sparse:checkSparseOriginalMasks(),field:exhaustiveCoefficients()},null,2));
