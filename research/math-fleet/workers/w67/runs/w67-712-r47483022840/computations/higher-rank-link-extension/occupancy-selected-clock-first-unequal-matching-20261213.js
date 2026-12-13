function firstUnequalCounts(counts,L){
  // Normalized multiset counts; occupied-label assignments multiply each count.
  const vals=[...counts.keys()].filter(a=>counts.get(a)>0).sort((a,b)=>a-b);
  const c=vals.map(a=>counts.get(a)),m=c.reduce((a,b)=>a+b,0);
  function choose(n,k){k=Math.min(k,n-k);let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-k+i)/BigInt(i);return z}
  let W=1n,rem=m;for(let n of c){W*=choose(rem,n);rem-=n}
  if(L%W)throw Error('occupied assignment multiplicity');
  const factor=L/W,key=vals.join(',')+';'+c.join(',');
  const cache=firstUnequalCounts.cache||(firstUnequalCounts.cache=new Map());
  if(!cache.has(key)){
    let states=new Map([[c.join(','),W]]),by=new Map(),unmatched=0n;
    for(let n=m;n>=2;n-=2){
      let next=new Map(),den=BigInt(n*(n-1));
      for(let [s,w] of states){
        let a=s.split(',').map(Number);
        for(let i=0;i<a.length;i++)if(a[i]){
          for(let j=i+1;j<a.length;j++)if(a[j]){
            let num=w*BigInt(a[i]*a[j]);if(num%den)throw Error('unequal divisibility');
            let k=vals[i]+','+vals[j];by.set(k,(by.get(k)||0n)+num/den);
          }
          if(a[i]>=2){
            let num=w*BigInt(a[i]*(a[i]-1));if(num%den)throw Error('equal divisibility');
            let b=a.slice();b[i]-=2;let k=b.join(',');next.set(k,(next.get(k)||0n)+num/den);
          }
        }
      }
      states=next;
    }
    for(let w of states.values())unmatched+=w;
    let paired=[...by.values()].reduce((a,b)=>a+b,0n);
    if(2n*paired+unmatched!==W)throw Error('matching mass');
    cache.set(key,{by,unmatched,W});
  }
  return new Map([...cache.get(key).by].map(([k,w])=>[k,w*factor]));
}

function adaptiveMatchingRegression(){
 let words=0,profiles=0,types=0,strict=0,unmatchedChecks=0;
 for(let m=0;m<=9;m++){
   const obs=new Map();
   for(let n=0;n<3**m;n++){
     let x=n,w=[],c=[0,0,0];for(let i=0;i<m;i++){let a=x%3;x=Math.floor(x/3);w.push(a);c[a]++}
     let key=c.join(','),o=obs.get(key)||{c,L:0n,by:new Map(),old:new Map(),unmatched:0n};o.L++;words++;
     let i=0;while(i+1<m&&w[i]===w[i+1])i+=2;
     if(i+1>=m)o.unmatched++;
     else if(w[i]<w[i+1]){let k=w[i]+','+w[i+1];o.by.set(k,(o.by.get(k)||0n)+1n);if(i===0)o.old.set(k,(o.old.get(k)||0n)+1n)}
     obs.set(key,o);
   }
   for(let o of obs.values()){
     let by=firstUnequalCounts(new Map(o.c.map((v,i)=>[i,v])),o.L);profiles++;
     let total=0n;
     for(let a=0;a<3;a++)for(let b=a+1;b<3;b++){let k=a+','+b,n=by.get(k)||0n,old=o.old.get(k)||0n;if(n!==(o.by.get(k)||0n)||n<old)throw Error('enumeration mismatch');if(n>old)strict++;total+=n;types++}
     if(2n*total+o.unmatched!==o.L)throw Error('unmatched count');unmatchedChecks++;
   }
 }
 return {words,profiles,types,strict,unmatchedChecks}
}

function adaptiveOverlapReplay(overlap,source,mixed,prior,prev,local,baseline){
 const needle="let vals=[...counts.keys()].sort((a,b)=>a-b);for(let i=0;i<vals.length;i++)for(let h=i+1;h<vals.length;h++){let a=vals[i],b=vals[h],num=L*BigInt(counts.get(a))*BigInt(counts.get(b)),den=BigInt(m)*BigInt(m-1);if(num%den)throw Error('pair divisibility');let pairs=num/den;if(!pairs)continue;let k=a+','+b;by.set(k,(by.get(k)||0n)+pairs)}";
 if(overlap.split(needle).length!==2)throw Error('missing or ambiguous matching patch');
 overlap=overlap.replace(needle,"for(let [k,pairs] of firstUnequalCounts(counts,L)){if(pairs)by.set(k,(by.get(k)||0n)+pairs)}");
 return new Function(overlap+"\nreturn selectedOverlapReplay;")()(firstUnequalCounts.toString()+"\n"+source,mixed,prior,prev,local,baseline);
}
