function endpointReplay(dyadicDensity,second,exact,full,adapt,overlap,base,mixed,prior,prev,local,baseline,dyadic){
 const needle="let exact=g.pairs*S*R*R*(S-C)/(C*(S-R)**2n);if(exact>a)a=exact;";
 if(exact.split(needle).length!==2)throw Error("ambiguous endpoint patch");
 exact=exact.replace(needle,needle+"let R0=rec.lowerPref*power(S-ceil(pp*t0,S),BigInt(rec.n-1),false)/S,C1=ceil(g.common*power(S-pp*t1/S,BigInt(g.sameCount),true),S);let end=(r,c)=>c>0n&&r<S?g.pairs*S*r*r*(S-c)/(c*(S-r)**2n):0n;let left=end(R0,C),right=end(R,C1),better=left<right?left:right;if(better>a)a=better;");
 return new Function(dyadicDensity+"\nreturn dyadicReplay")()(second,exact,full,adapt,overlap,base,mixed,prior,prev,local,baseline,dyadic);
}
function endpointRegression(){
 let checks=0,strict=0,intervals=0;
 const d=8n,cmp=(x,y)=>x[0]*y[1]-y[0]*x[1],ratio=(r,dr,c,dc)=>c===0n||r===dr?[0n,1n]:[r*r*(dc-c),c*(dr-r)**2n];
 for(let a=0n;a<=d;a++)for(let b=a;b<=d;b++)for(let e=0n;e<=6n;e++)for(let f=0n;f<=e;f++){
  let rs=[],cs=[],vals=[],dr=d**(e+1n),dc=d**(f+1n);
  for(let v=0n;v<=d;v++){let r=a*v**e,c=b*v**f;rs.push(r);cs.push(c);vals.push(ratio(r,dr,c,dc))}
  for(let i=0;i<8;i++)for(let j=i+1;j<=8;j++){
    let lo=cmp(vals[i],vals[j])<=0n?vals[i]:vals[j],old=ratio(rs[i],dr,cs[j],dc);
    // Zero-convention endpoints can be weaker than the previous cross bound; replay retains max.
    if(cmp(lo,old)>0n)strict++;intervals++;
    for(let k=i+1;k<j;k++){if(cmp(vals[k],lo)<0n)throw Error("endpoint lower bound");checks++}
  }
 }
 return {checks,intervals,strict};
}
