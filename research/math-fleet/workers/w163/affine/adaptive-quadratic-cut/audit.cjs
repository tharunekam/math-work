function audit(){
  const A=(p,msg)=>{if(!p)throw Error(msg)};
  let rng=0x9e3779b9;function rand(){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0}
  const pc=x=>{let c=0;while(x){x&=x-1n;c++}return c};
  const bit=(x,i)=>(x>>i)&1;
  const pair=(n)=>{let r=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)r.push([i,j]);return r};
  const wedge=(a,b,ps)=>{let z=0n;ps.forEach(([i,j],k)=>{if((bit(a,i)&bit(b,j))^(bit(a,j)&bit(b,i)))z|=1n<<BigInt(k)});return z};
  const rank=rows=>{let basis=new Map;for(let x of rows){while(x){let h=x.toString(2).length-1;if(basis.has(h))x^=basis.get(h);else{basis.set(h,x);break}}}return basis.size};
  const polarRow=(a,b,qs)=>{let z=0n;qs.forEach(([i,j],k)=>{let t=((a>>BigInt(i))&(b>>BigInt(j)))^((a>>BigInt(j))&(b>>BigInt(i)));if(t&1n)z|=1n<<BigInt(k)});return z};
  let result={rankChecks:0,independentRankChecks:0,dependentRankChecks:0,derivativeChecks:0,evenMaskChecks:0,boxChecks:0,graphFourierChecks:0,greedyInvariantChecks:0,gramPackingChecks:0,nontrivialPackingChecks:0};
  for(let m=2;m<=8;m++){
    const N=1<<m,ps=pair(m),qs=pair(ps.length),w=(a,b)=>wedge(a,b,ps),R=(a,b)=>polarRow(a,b,qs);
    const forms=(s,u,v)=>{let X=[],Y=[];for(let i=0;i<m;i++){let e=1<<i;X.push(R(w(e,v),w(s,u))^R(w(u,v),w(s,e)));Y.push(R(w(u,e),w(s,v))^R(w(u,v),w(s,e)))}return [X,Y]};
    const checks=m<=4?(N-1)*N*N:400;
    for(let j=0;j<checks;j++){
      let s=m<=4?1+Math.floor(j/(N*N)):1+rand()%(N-1),u=m<=4?Math.floor(j/N)%N:rand()%N,v=m<=4?j%N:rand()%N;
      let [X,Y]=forms(s,u,v),r=rank(X.concat(Y));
      if(u!==0&&u!==s&&v!==0&&v!==s&&v!==u&&v!==(u^s)){
        A(r===2*m-3,"independent rank");result.independentRankChecks++;
      }else {
        let expected;
        if(u===0||v===0||(u===s&&v===s))expected=0;
        else if(u===v||u===s||v===s)expected=m-2;
        else if((u^v)===s)expected=2*(m-2);
        else throw Error("dependent classification");
        A(r===expected,"dependent rank "+[m,s,u,v,r,expected]);result.dependentRankChecks++;
      }
      result.rankChecks++;
    }
    for(let rep=0;rep<12;rep++){
      let coeff=0n,lin=0n;qs.forEach((_,i)=>{if(rand()&1)coeff|=1n<<BigInt(i)});ps.forEach((_,i)=>{if(rand()&1)lin|=1n<<BigInt(i)});let c=rand()&1;
      let B=(a,b)=>pc(R(a,b)&coeff)&1;
      let Q=a=>{let z=c^(pc(a&lin)&1);qs.forEach(([i,j],k)=>{if(((coeff>>BigInt(k))&1n)&&((a>>BigInt(i))&1n)&&((a>>BigInt(j))&1n))z^=1});return z};
      let P=(s,x,y)=>B(w(x,y),w(s,x^y));
      let K=(a,x,y)=>Q(w(a^x,a^y));
      for(let j=0;j<80;j++){
        let s=1+rand()%(N-1),u=rand()%N,v=rand()%N,x=rand()%N,y=rand()%N;
        let lhs=P(s,x,y)^P(s,x^u,y)^P(s,x,y^v)^P(s,x^u,y^v);
        let rhs=B(w(x,v),w(s,u))^B(w(u,v),w(s,x))^B(w(u,y),w(s,v))^B(w(u,v),w(s,y))^B(w(u,v),w(s,u^v));
        A(lhs===rhs,"rectangle derivative");result.derivativeChecks++;
        let S=Array.from({length:2*(1+rand()%4)},()=>rand()%N);let sum=S.reduce((a,b)=>a^b,0);
        let lhs2=S.reduce((a,b)=>a^K(b,x,y),0);
        let rhs2=P(sum,x,y)^S.reduce((a,b)=>a^Q(w(b,x^y)),0);
        A(lhs2===rhs2,"even mask expansion");result.evenMaskChecks++;
      }
      if(m<=4){
        let s=1+rand()%(N-1),a=rand()%N,b=a^s;
        let M=Array.from({length:N},(_,x)=>Array.from({length:N},(_,y)=>1-2*(K(a,x,y)^K(b,x,y))));
        let box=0;for(let x=0;x<N;x++)for(let xp=0;xp<N;xp++){let v=0;for(let y=0;y<N;y++)v+=M[x][y]*M[xp][y];box+=v*v}
        let d=0;for(let u=0;u<N;u++)for(let v=0;v<N;v++){let [X,Y]=forms(s,u,v);if(X.concat(Y).every(z=>!(pc(z&coeff)&1)))d++}
        A(box>=0&&box<=d*N*N,"box bound");result.boxChecks++;
        let g=Array.from({length:N},()=>Array(N).fill(0));for(let x=0;x<N;x++)for(let y=x+1;y<N;y++)g[x][y]=g[y][x]=rand()&1;
        let C=(a,x,y)=>K(a,x,y)^g[a][x]^g[a][y]^g[x][y];
        for(let color=0;color<2;color++){
          let anc=[],U=Array.from({length:N},(_,i)=>i);
          for(let t=0;t<=Math.min(5,m+1)&&U.length;t++){
            for(let x=0;x<N;x++)for(let y=0;y<N;y++){
              let J=anc.every(a=>C(a,x,y)===color)?1:0;
              let sum=0;for(let mask=0;mask<(1<<anc.length);mask++){let z=0;anc.forEach((a,i)=>{if(bit(mask,i))z^=C(a,x,y)^color});sum+=1-2*z}
              A(sum===J*(1<<anc.length),"Fourier graph");result.graphFourierChecks++;
            }
            for(let x of U)for(let i=0;i<anc.length;i++)for(let j=i+1;j<anc.length;j++){A(C(anc[i],anc[j],x)===color,"candidate invariant");result.greedyInvariantChecks++}
            let available=U.filter(x=>!anc.includes(x));if(!available.length)break;
            let a=available[rand()%available.length];U=U.filter(x=>anc.every(b=>C(b,a,x)===color));anc.push(a);
          }
        }
        if(m<=3){
          function cut(M){let max=0;for(let mask=0;mask<(1<<N);mask++){let s=0;for(let y=0;y<N;y++){let v=0;for(let x=0;x<N;x++)v+=(1-2*bit(mask,x))*M[x][y];s+=Math.abs(v)}max=Math.max(max,s)}return max/(N*N)}
          let Ks=Array.from({length:N},(_,a)=>Array.from({length:N},(_,x)=>Array.from({length:N},(_,y)=>1-2*K(a,x,y))));
          let eta=0;for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)eta=Math.max(eta,cut(Ks[a].map((r,x)=>r.map((v,y)=>v*Ks[b][x][y]))));
          let G=g.map(r=>r.map(v=>1-2*v));
          for(let eps of [.75,.875,.9375,1]){
            if(eps*eps<=eta)continue;
            let r=Ks.filter(M=>cut(M.map((row,x)=>row.map((v,y)=>v*G[x][y])))>eps).length;
            A(r*(eps*eps-eta)<=1-eta+1e-12,"Gram packing");result.gramPackingChecks++;if(r>0)result.nontrivialPackingChecks++;
          }
        }
      }
    }
  }
  // Independent synthetic Gram test: orthogonal Walsh masks on 16x16, then arbitrary switch.
  {let N=16;let masks=Array.from({length:N},(_,a)=>Array.from({length:N*N},(_,i)=>1-2*(pc(BigInt(a&(i%N)))&1)));
   for(let j=0;j<100;j++){let G=Array.from({length:N*N},()=>1-2*(rand()&1));let correlations=masks.map(M=>Math.abs(M.reduce((s,v,i)=>s+v*G[i],0)/(N*N)));for(let e of [.125,.25,.5]){let r=correlations.filter(v=>v>e).length;A(r*e*e<=1,"orthogonal packing");result.gramPackingChecks++;if(r>0)result.nontrivialPackingChecks++}}}
  return JSON.stringify(result);
}
console.log(audit());
