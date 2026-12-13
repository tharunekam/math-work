function exactRelativeReplay(full,adapt,overlap,base,mixed,prior,prev,local,baseline){
 const needle="let a=g.pairs*R*R*(s+s*s/S)/(S*S);";
 if(full.split(needle).length!==2)throw Error("ambiguous exact ratio patch");
 full=full.replace(needle,needle+"if(S-s<C)C=S-s;if(C>0n&&R<S){let exact=g.pairs*S*R*R*(S-C)/(C*(S-R)**2n);if(exact>a)a=exact;}");
 return new Function(full+"\nreturn fullBlockerReplay;")()(adapt,overlap,base,mixed,prior,prev,local,baseline);
}

function regression(){
 let checks=0,strict=0,endpoints=0;
 // c,C,r,R are numerator integers on a common probability grid.
 for(let d=1n;d<=18n;d++)for(let C=0n;C<=d;C++)for(let R=0n;R<=C;R++)for(let c=C;c<=d;c++)for(let r=0n;r<=R;r++){
  const lhs=r*r*(d-c)*C*(d-R)**2n,rhs=R*R*(d-C)*c*(d-r)**2n;
  if(lhs>rhs)throw Error("directed relative cross inequality");checks++;
  if(c>0n&&r<d){let s=d-c;
   // exact increment >= previous J=2 increment at identical endpoints.
   const old=r*r*(s*d+s*s)*c*(d-r)**2n,ne=r*r*(d-c)*d**4n;
   if(old>ne)throw Error("geometric comparison");if(old<ne)strict++;
  }else endpoints++;
 }
 return {checks,strict,endpoints};
}
