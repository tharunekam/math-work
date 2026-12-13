function unequalRegression(){
 const q=6n,cmp=(a,b)=>a[0]*b[1]-b[0]*a[1];
 const rat=(r,s,c,dr,ds,dc)=>c===0n||r===dr||s===ds?[0n,1n]:[r*s*(dc-c),c*(dr-r)*(ds-s)];
 let pairs=0,physical=0,intervals=0,interior=0,strict=0,slope=0,matching=0;
 for(let c=0n;c<=q;c++)for(let a=0n;a<=q;a++)for(let b=0n;b<=q;b++){
  let n=0n;
  for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(let w=0;w<2;w++){
   let wt=(u?c:q-c)*(v?a:q-a)*(w?b:q-b);
   if(!(u&&v)&&!(u&&w))n+=wt;physical++;
  }
  if(n!==q**3n-c*a*q-c*b*q+c*a*b)throw Error("physical probability");
  if(n*q!==(q*q-c*a)*(q*q-c*b)+c*(q-c)*a*b)throw Error("pair covariance");
  pairs++;
 }
 for(let d=0n;d<=q;d++)for(let a=0n;a<=d;a++)for(let b=0n;b<=d;b++)
 for(let e=0n;e<=5n;e++)for(let g=0n;g<=5n;g++)for(let f=0n;f<=e&&f<=g;f++){
   let dr=q**(e+1n),ds=q**(g+1n),dc=q**(f+1n),rs=[],ss=[],cs=[],vals=[];
   for(let v=0n;v<=q;v++){
    let r=a*v**e,s=b*v**g,c=d*v**f;rs.push(r);ss.push(s);cs.push(c);vals.push(rat(r,s,c,dr,ds,dc));
    if(r<dr&&s<ds&&c<dc){
      let den=(dr-r)*(ds-s)*(dc-c),x=e*dr*(ds-s)*(dc-c),z=g*ds*(dr-r)*(dc-c),y=f*dc*(dr-r)*(ds-s);
      let L=x+z-y,der=x*x+z*z-y*y-(e*x+g*z-f*y)*den;
      let residual=der-(x+z+y-f*den)*L;
      if(residual!==-2n*x*z-((e-f)*x+(g-f)*z)*den||residual>0n)throw Error("slope certificate");
      slope++;
    }
   }
   for(let i=0;i<6;i++)for(let j=i+1;j<=6;j++){
    let lo=cmp(vals[i],vals[j])<=0n?vals[i]:vals[j],old=rat(rs[i],ss[i],cs[j],dr,ds,dc);
    if(cmp(lo,old)>0n)strict++;
    intervals++;
    for(let k=i+1;k<j;k++){if(cmp(vals[k],lo)<0n)throw Error("endpoint");interior++}
   }
 }
 for(let a=0;a<=9;a++)for(let b=0;b<=9;b++)for(let c=0;c<=9;c++)for(let d=0;d<=9;d++){
  let sizes=[a,b,c,d],old=sizes.reduce((s,n)=>s+Math.floor(n/2),0),left=sizes.reduce((s,n)=>s+n%2,0);
  if(old+Math.floor(left/2)!==Math.floor((a+b+c+d)/2))throw Error("residual matching");
  matching++;
 }
 return {pairs,physical,intervals,interior,strict,slope,matching};
}
if (typeof module !== 'undefined' && require.main === module) console.log(JSON.stringify(unequalRegression()));
