function fullBlockerReplay(adapt,overlap,base,mixed,prior,prev,local,baseline){
 function patch(a,b){if(overlap.split(a).length!==2)throw Error("ambiguous patch: "+a);overlap=overlap.replace(a,b)}
 patch("rec.pairGroups.push({pairs,fixed:S*fixed/P,same})","let common=S;for(let h of rec.before)if(cnt.get(h))common=ceil(common*powZ(h,cnt.get(h),true),S);rec.pairGroups.push({pairs,fixed:S*fixed/P,same,common,sameCount:Math.max(0,(cnt.get(j)||0)-1)})");
 patch("let a=g.pairs*R*R*s/(S*S);","let C=ceil(g.common*power(S-same,BigInt(g.sameCount),true),S),lo=S-C;if(lo>s)s=lo;let a=g.pairs*R*R*(s+s*s/S)/(S*S);");
 return new Function(adapt+"\nreturn adaptiveOverlapReplay;")()(overlap,base,mixed,prior,prev,local,baseline);
}
