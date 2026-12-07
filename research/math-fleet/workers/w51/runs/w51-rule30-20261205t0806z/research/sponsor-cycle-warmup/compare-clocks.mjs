function compareClocks(maxWidth=8,maxLength=8,periods=4,warmups=5){
 let powerTests=0,rotationTests=0,stableRotations=0,strictCutExample=null;
 const byWidth=[];
 for(let K=0;K<=maxWidth;K++){
  const n=2**K,flags=Array.from({length:n},(_,s)=>1n<<BigInt(s)),all=(1n<<BigInt(n))-1n,even=K===0?1n:all/3n;
  const succ=[0,1].map(a=>flags.map((_,s)=>K===0?1n:(flags[(((s<<1)|a)^(s|(s>>1)))&(n-1)]|flags[(((s<<1)|a)^(s|(s>>1)|(1<<(K-1))))&(n-1)])));
  const cache=[new Map(),new Map()],orbit=new Map();
  function image(A,a){if(!cache[a].has(A)){let B=0n;for(let i=0;i<n;i++)if(A&flags[i])B|=succ[a][i];cache[a].set(A,B)}return cache[a].get(A)}
  function periodic(word){
    if(!orbit.has(word)){let A=all;const tests=[];for(let j=0;j<=n;j++){let B=A,ok=true;for(const letter of word){const a=+letter;if(a===0&&(B&even)!==0n&&(B&(all^even))!==0n)ok=false;B=image(B,a)}if(!B||(B&A)!==B)throw Error("containment");tests.push(ok);if(B===A)break;A=B}orbit.set(word,tests)}
    return orbit.get(word)
  }
  const at=(arr,m)=>arr[Math.min(m,arr.length-1)];
  let words=0;
  for(let len=0;len<=maxLength;len++)for(let j=0;j<2**len;j++){
    const w=Array.from({length:len},(_,i)=>String((j>>i)&1)).join(""),old=periodic(w);words++;
    for(let r=1;r<=periods;r++){const pw=periodic(w.repeat(r));for(let m=0;m<=warmups;m++){
      if(at(pw,m)!==at(old,m*r))throw Error("power "+[K,w,m,r]);powerTests++;
    }}
    for(let i=0;i<=len;i++){const v=w.slice(i)+w.slice(0,i),rot=periodic(v);if(at(rot,n-1)!==at(old,n-1))throw Error("stable rotation");stableRotations++;
      for(let m=0;m<=warmups;m++){if(at(old,m)&&!at(rot,m+1))throw Error("rotation transfer");if(!strictCutExample&&at(old,m)&&!at(rot,m))strictCutExample={width:K,word:w,cut:i,rotation:v,warmup:m};rotationTests++}
    }
  }
  byWidth.push({width:K,base_words:words,distinct_direct_period_orbits:orbit.size})
 }
 return{maxWidth,maxLength,period_multipliers:[1,periods],warmups:[0,warmups],power_equalities:powerTests,one_more_implications:rotationTests,saturated_rotation_equalities:stableRotations,example_needing_an_extra_period:strictCutExample,byWidth}
}
console.log(JSON.stringify(compareClocks(),null,2));
