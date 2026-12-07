function integralGeodesicStats(A){
 let [a,b,c,d]=A;for(let left=0;left<2;left++){for(let right=0;right<2;right++){
  const sign=a>0&&b>0&&c>0&&d>0?1:a<0&&b<0&&c<0&&d<0?-1:0;
  if(sign){let aa=sign*a,bb=sign*b,cc=sign*c,dd=sign*d;const rev=[];
   while(aa!==1||bb!==0||cc!==0||dd!==1){
    if(bb>=aa&&dd>=cc){const k=Math.min(aa?Math.floor(bb/aa):Infinity,cc?Math.floor(dd/cc):Infinity);if(k<1)throw Error("R run");rev.push(k);bb-=k*aa;dd-=k*cc;}
    else if(aa>=bb&&cc>=dd){const k=Math.min(bb?Math.floor(aa/bb):Infinity,dd?Math.floor(cc/dd):Infinity);if(k<1)throw Error("L run");rev.push(-k);aa-=k*bb;cc-=k*dd;}
    else throw Error("nonmonotone columns");}
   let x=left,y=1-left,a0=1n,b0=1n,a2=left?2n:1n,b2=left?1n:2n;
   for(let j=rev.length-1;j>=0;j--){const k=rev[j];if(k>0){const alt=k===1&&y<x;b0=a0+(alt?b0:0n);b2=2n*a2+(alt?2n*b2:0n);x+=k;y=x+1;}
    else{const alt=k===-1&&x<y;a0=b0+(alt?a0:0n);a2=2n*b2+(alt?2n*a2:0n);y-=k;x=y+1;}}
   const h=right?y:x,weighted=right?b2:a2;if(weighted%2n)throw Error("expected a rotation");return {h,projective:right?b0:a0,signed:weighted/2n};
  }
  [a,b,c,d]=[b,-a,d,-c];}
  [a,b,c,d]=[-c,-d,a,b];
 }throw Error("expected nonzero-entry determinant-one integral matrix");
}

export function integralSignedWordCounts(A){
 if(A.length!==4||A.some(x=>!Number.isSafeInteger(x))||BigInt(A[0])*BigInt(A[3])-BigInt(A[1])*BigInt(A[2])!==1n)throw Error("expected determinant-one four-coordinate integer matrix");
 if(!A.includes(0)){const r=integralGeodesicStats(A);return {h:r.h,projectiveHeight:r.h,projective:r.projective,signed:r.signed};}
 const [a,b,c,d]=A;if(b===0&&c===0)return a===1?{h:0,projectiveHeight:0,projective:1n,signed:1n}:{h:2,projectiveHeight:0,projective:1n,signed:2n};
 if(a===0&&d===0)return {h:1,projectiveHeight:1,projective:1n,signed:1n};
 const left=([a,b,c,d])=>[c,d,-a,-b],right=([a,b,c,d])=>[-b,a,-d,c];
 for(const l of [0,1])for(const r of [0,1]){let W=l?left(A):A;if(r)W=right(W);let [u,v,w,j]=W;
  if(w||u!==j||Math.abs(u)!==1||!v)continue;const k=Math.abs(v),pheight=k+l+r;
  if(!l&&!r&&u<0)return {h:k+2,projectiveHeight:k,projective:1n,signed:2n*(BigInt(k)+1n)};
  const special=l===1&&r===1&&k===1;return {h:pheight,projectiveHeight:pheight,projective:special?2n:1n,signed:special?3n:(l===1&&r===1?2n:1n)};
 }throw Error("zero-entry matrix has no parabolic orientation");
}
