function dyadicCounts(counts,L,first){
 const vals=[...counts.keys()].filter(a=>counts.get(a)>0).sort((a,b)=>a-b);let c=vals.map(a=>counts.get(a)),n=c.reduce((a,b)=>a+b,0),s=1;
 function multi(c){let rem=c.reduce((a,b)=>a+b,0),z=1n;for(let k of c){for(let i=1;i<=k;i++)z=z*BigInt(rem-k+i)/BigInt(i);rem-=k}return z}
 let W=multi(c);if(L%W)throw Error("profile factor");let factor=L/W,by=new Map(),unmatched=W;
 while(n>=2&&unmatched){
   const stage=first(new Map(vals.map((v,i)=>[v,c[i]])),unmatched);
   let pairs=0n;for(const [k,v] of stage){if(v){by.set(s===1?k:k+","+s,v*factor);pairs+=v}}
   const odd=c.filter(x=>x%2).length;const next=c.map(x=>Math.floor(x/2));const expected=odd===n%2?multi(next):0n;
   if(2n*pairs+expected!==unmatched)throw Error("dyadic stage mass");
   unmatched=expected;c=next;n=Math.floor(n/2);s*=2;
 }
 if(unmatched>1n)throw Error("maximality");
 let total=[...by.values()].reduce((a,b)=>a+b,0n);if(2n*total+unmatched*factor!==L)throw Error("final mass");
 return {by,unmatched:unmatched*factor};
}

function dyadicRegression(first){
 let words=0,profiles=0,comparisons=0,strictProfiles=0,newPairs=0n,intersectionChecks=0;
 function mate(w){let m=w.length;for(let s=1;s*2<=m;s*=2)for(let i=0;i+2*s<=m;i+=2*s){let a=w[i],b=w[i+s];if(a!==b){let v=w.slice();for(let j=0;j<s;j++){v[i+j]=b;v[i+s+j]=a}return {v,a,b,s}}}return null}
 for(let m=0;m<=10;m++){let obs=new Map();for(let u=0;u<3**m;u++){let x=u,w=[],c=[0,0,0];for(let i=0;i<m;i++){let a=x%3;x=Math.floor(x/3);w.push(a);c[a]++}words++;let k=c.join(","),o=obs.get(k)||{c,L:0n,by:new Map(),unmatched:0n};o.L++;let a=mate(w);if(!a)o.unmatched++;else{let b=mate(a.v);if(!b||b.v.join(",")!==w.join(",")||b.s!==a.s)throw Error("involution");let loss=w.reduce((z,v,i)=>z+v-Math.min(v,a.v[i]),0);if(loss!==a.s*Math.abs(a.a-a.b))throw Error("intersection");intersectionChecks++;if(a.a<a.b){let k=a.a+","+a.b+(a.s===1?"":","+a.s);o.by.set(k,(o.by.get(k)||0n)+1n)}}obs.set(k,o)}
 for(let o of obs.values()){profiles++;let counts=new Map(o.c.map((c,i)=>[i,c])),r=dyadicCounts(counts,o.L,first);if(r.unmatched!==o.unmatched||r.unmatched!==o.L%2n)throw Error("unmatched enumeration");for(let k of new Set([...r.by.keys(),...o.by.keys()])){comparisons++;if((r.by.get(k)||0n)!==(o.by.get(k)||0n))throw Error("count mismatch")}let orig=first(counts,o.L),gain=[...r.by.values()].reduce((a,b)=>a+b,0n)-[...orig.values()].reduce((a,b)=>a+b,0n);if(gain>0n){strictProfiles++;newPairs+=gain}}}
 return {words,profiles,comparisons,strictProfiles,newPairs:String(newPairs),intersectionChecks};
}
