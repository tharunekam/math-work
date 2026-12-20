function audit() {
  const choose2=n=>n*(n-1)/2;
  const pop=new Uint8Array(65536);
  for(let i=1;i<pop.length;i++)pop[i]=pop[i>>1]+(i&1);
  const bits=x=>pop[x&65535]+pop[x>>>16];
  const pivots=new Int16Array(8);
  function rank2(A,n){
    pivots.fill(0);let r=0;
    for(let i=0;i<n;i++){
      let v=A&((1<<n)-1);A>>>=n;
      while(v){const p=31-Math.clz32(v);if(!pivots[p]){pivots[p]=v;r++;break;}v^=pivots[p];}
    }
    return r;
  }
  function digits(code,n,p){return Array.from({length:n},()=>{const d=code%p;code=Math.floor(code/p);return d;});}
  function rank(A,n,p){
    A=A.slice();let r=0;
    for(let j=0;j<n;j++){
      let i=r;while(i<n&&!A[i*n+j])i++;if(i===n)continue;
      for(let k=0;k<n;k++)[A[i*n+k],A[r*n+k]]=[A[r*n+k],A[i*n+k]];
      for(let a=r+1;a<n;a++){const x=A[r*n+j],y=A[a*n+j];for(let k=j;k<n;k++)A[a*n+k]=(x*A[a*n+k]-y*A[r*n+k]+p*p)%p;}
      r++;
    }
    return r;
  }
  function templateData(sizes,p){
    const t=sizes.length,n=sizes.reduce((a,b)=>a+b,0),cls=sizes.flatMap((s,i)=>Array(s).fill(i));
    const all=Array.from({length:p**(t*t)},(_,k)=>digits(k,t*t,p));
    const weighted=all.map(T=>{const dst=Array(n+1).fill(Infinity);for(const B of all){
      let e=0;for(let i=0;i<t;i++)for(let j=0;j<t;j++)if(B[t*i+j]!==T[t*i+j])e+=sizes[i]*(sizes[j]-Number(i===j));
      const r=rank(B,t,p);dst[r]=Math.min(dst[r],e);
    }return dst;});return {cls,n,t,all,weighted};
  }
  function testDirected(sizes,p){
    const {cls,n,t,all,weighted}=templateData(sizes,p),full=all.map(()=>Array(n+1).fill(Infinity));
    let matrices=0;
    if(p===2){
      const outside=[],diag=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)(i===j?diag:outside).push(i*n+j);
      const diagBits=Array.from({length:1<<n},(_,m)=>diag.reduce((v,z,j)=>v|((m>>j&1)<<z),0));
      const targetMasks=all.map(T=>outside.reduce((m,z,j)=>m|(T[cls[Math.floor(z/n)]*t+cls[z%n]]<<j),0));
      const packed=new Uint32Array(1<<outside.length);
      for(let s=0;s<packed.length;s++){
        if(s)packed[s]=packed[s&(s-1)]|(1<<outside[31-Math.clz32(s&-s)]);
        let minRank=n;for(const d of diagBits){minRank=Math.min(minRank,rank2(packed[s]|d,n));matrices++;}
        for(let h=0;h<all.length;h++)full[h][minRank]=Math.min(full[h][minRank],bits(s^targetMasks[h]));
      }
    }else{
      for(let m=0;m<p**(n*n);m++){const A=digits(m,n*n,p),r=rank(A,n,p);matrices++;
        for(let h=0;h<all.length;h++){let e=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j&&A[i*n+j]!==all[h][cls[i]*t+cls[j]])e++;
          full[h][r]=Math.min(full[h][r],e);}
      }
    }
    for(let h=0;h<all.length;h++){
      for(let k=1;k<=n;k++){full[h][k]=Math.min(full[h][k],full[h][k-1]);weighted[h][k]=Math.min(weighted[h][k],weighted[h][k-1]);}
      if(String(full[h])!==String(weighted[h]))throw Error("directed quotient");
    }
    return {sizes,field:p,matrices,templates:all.length,budgets:all.length*(n+1)};
  }
  function testRounding(sizes,p){
    const {cls,n,t,all}=templateData(sizes,p);
    const targets=all.filter(T=>T.every((v,k)=>v===T[(k%t)*t+Math.floor(k/t)]));
    let reps=[[]];for(let i=0;i<t;i++){const pairs=[];for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(cls[x]===i&&cls[y]===i&&(x!==y||sizes[i]===1))pairs.push([x,y]);
      reps=reps.flatMap(S=>pairs.map(q=>[...S,q]));}
    const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    function scores(A,T){let pair=0,directed=0,crossDouble=0;for(const [i,j] of pairs){
      const h=A[i*n+j]!==T[cls[i]*t+cls[j]],v=A[j*n+i]!==T[cls[j]*t+cls[i]];
      directed+=Number(h)+Number(v);pair+=Number(h||v);crossDouble+=Number(h&&v&&cls[i]!==cls[j]);
    }return {pair,directed,crossDouble};}
    let inputTests=0,compressedTests=0,strictPerMatrixGap=0;
    for(let m=0;m<p**(n*n);m++){const A=digits(m,n*n,p);
      const expanded=reps.map(S=>Array.from({length:n*n},(_,z)=>A[n*S[cls[Math.floor(z/n)]][0]+S[cls[z%n]][1]]));
      for(const T of targets){const base=scores(A,T);let summed=0,dir=0,min=Infinity;
        for(const B of expanded){const z=scores(B,T);summed+=z.pair;dir+=z.directed;min=Math.min(min,z.pair);compressedTests++;}
        if(summed>reps.length*(base.pair+base.crossDouble)||dir!==reps.length*base.directed)throw Error("rounding");
        if(min>base.pair)strictPerMatrixGap++;inputTests++;
      }
    }return {sizes,field:p,inputTests,compressedTests,strictPerMatrixGap};
  }
  function testParts(){
    let graphs=0,cliqueSupports=0,wholePartSupports=0,sharpPositive=0;
    function check(parts){const n=parts.reduce((a,b)=>a+b,0),b=parts.at(-1),A=n-b,x=Math.min(b,A);
      const expected=parts.slice(0,-1).reduce((a,p)=>a+choose2(p),0)+choose2(x)+A*(b-x);
      let pos=0;const pm=parts.map(p=>{const mask=((1<<p)-1)<<pos;pos+=p;return mask;});
      const edges=choose2(n)-parts.reduce((a,p)=>a+choose2(p),0);let best=Infinity,restricted=Infinity;
      for(let S=0;S<1<<n;S++){let inside=0;for(const m of pm)inside+=choose2(bits(m&S));const cost=edges-choose2(bits(S))+2*inside;
        best=Math.min(best,cost);cliqueSupports++;
        if(pm.every(m=>(m&S)===0||(m&S)===m)){restricted=Math.min(restricted,cost);wholePartSupports++;}}
      if(best!==expected)throw Error("multipartite optimum");
      if(A>0 && (3*A+1)*restricted>(4*A+2)*best)throw Error("sharp bound");
      if(best && (3*A+1)*restricted===(4*A+2)*best)sharpPositive++;
      if(A>0&&b===2*A+1&&parts.slice(0,-1).every(p=>p===1)&&(3*A+1)*restricted!==(4*A+2)*best)throw Error("split equality");
      graphs++;}
    function split(n,low,a){if(!n){check(a);return;}for(let x=low;x<=n;x++)split(n-x,x,[...a,x]);}
    for(let n=1;n<=14;n++)split(n,1,[]);return {verticesThrough:14,graphs,cliqueSupports,wholePartSupports,sharpPositive};
  }
  function gap(a,b){
    const n=a+b,am=(1<<a)-1,bm=((1<<n)-1)^am;let best=Infinity,restricted=Infinity,factorPairs=0;
    const constant=u=>(!(u&am)||(u&am)===am)&&(!(u&bm)||(u&bm)===bm);
    for(let u=0;u<1<<n;u++)for(let v=0;v<1<<n;v++){
      let e=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
        const T=Number((i<a)!==(j<a));if((u>>i&v>>j&1)!==T||(u>>j&v>>i&1)!==T)e++;}
      factorPairs++;best=Math.min(best,e);if(constant(u)&&constant(v))restricted=Math.min(restricted,e);
    }
    return {sizes:[a,b],factorPairs,best,restricted};
  }
  const output={directed:[testDirected([2,2],2),testDirected([2,3],2),testDirected([1,2],3)],
    rounding:[testRounding([2,2],2),testRounding([1,2],3)],multipartite:testParts(),starGap:gap(1,3),bipartiteGap:gap(2,5)};
  if(output.bipartiteGap.best!==8||output.bipartiteGap.restricted!==10||output.starGap.best!==2||output.starGap.restricted!==3)throw Error("strict gap");
  return output;
}

console.log(JSON.stringify(audit(), null, 2));
