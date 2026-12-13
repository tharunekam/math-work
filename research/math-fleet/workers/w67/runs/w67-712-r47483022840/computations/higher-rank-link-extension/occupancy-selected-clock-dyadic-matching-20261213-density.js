function dyadicReplay(second,exact,full,adapt,overlap,base,mixed,prior,prev,local,baseline,dyadic){
 function patch(src,a,b){if(src.split(a).length!==2)throw Error("ambiguous dyadic patch "+a);return src.replace(a,b)}
 let original=new Function(adapt+"\nreturn firstUnequalCounts")();
 let wrapper="function firstUnequalCounts(counts,L){const first=("+original.toString()+");const dyadic=("+new Function(dyadic+"\nreturn dyadicCounts")().toString()+");return dyadic(counts,L,first).by;}";
 adapt=patch(adapt,"firstUnequalCounts.toString()",JSON.stringify(wrapper));
 overlap=patch(overlap,"let [a,b]=key.split(',').map(Number),w=rec.par.slice(),idx=w.indexOf(b);if(idx<0)throw Error('bad intersection');if(a)w[idx]=a;else w.splice(idx,1);","let [a,b,s=1]=key.split(',').map(Number),w=rec.par.slice();for(let h=0;h<s;h++){let idx=w.indexOf(b);if(idx<0)throw Error('bad dyadic intersection');if(a)w[idx]=a;else w.splice(idx,1);}");
 return new Function(second+"\nreturn secondRelativeReplay")()(exact,full,adapt,overlap,base,mixed,prior,prev,local,baseline);
}
