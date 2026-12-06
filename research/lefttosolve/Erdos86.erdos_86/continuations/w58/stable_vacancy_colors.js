"use strict";
function check(b,s){if(!b)throw Error(s);}
function Q(a,b=1){return [BigInt(a),BigInt(b)];}
function add(x,y){return [x[0]*y[1]+y[0]*x[1],x[1]*y[1]];}
function sub(x,y){return [x[0]*y[1]-y[0]*x[1],x[1]*y[1]];}
function mul(x,y){return [x[0]*y[0],x[1]*y[1]];}
function le(x,y){return x[0]*y[1]<=x[1]*y[0];}
function eq(x,y){return x[0]*y[1]===x[1]*y[0];}

function geometry(n){
  const N=2**n,edge=Array.from({length:N},()=>Array(n)),sq=Array.from({length:N},()=>Array.from({length:n},()=>Array(n)));
  const edgeAxis=[],squares=[];
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!((x>>i)&1)){let a=edgeAxis.length;edgeAxis.push(i);edge[x][i]=edge[x^(1<<i)][i]=a;}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){
    const a=squares.length;squares.push([edge[x][i],edge[x][j],edge[x^(1<<i)][j],edge[x^(1<<j)][i]]);
    for(const v of [x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)])sq[v][i][j]=sq[v][j][i]=a;
  }
  const valid=[];
  for(let H=0;H<2**edgeAxis.length;H++){
    const flags=squares.map(s=>s.reduce((z,e)=>z+((H>>e)&1),0));if(flags.includes(4))continue;
    valid.push([H,flags]);
  }
  return {n,N,edge,sq,squares,edgeAxis,valid};
}

function fixture(G,colors,r,aw,m,cut){
  const {n,N,edge,sq,squares,edgeAxis,valid}=G,P=aw.reduce((a,b)=>a+b,0),K=cut;
  // P is 2, 3, or 4. The scale makes all cutoff weights integral.
  const L=12,D=L**(m-1),Psum=m*(m-1)/2;
  const alpha=Array.from({length:N},(_,x)=>{
    const a=Array(r).fill(0);for(let i=0;i<n;i++)a[colors[edge[x][i]]]+=aw[i];return a;
  });
  const mono=Array(squares.length).fill(0),newEdgeMass=Array(edgeAxis.length).fill(0),
    allRootMass=Array(edgeAxis.length).fill(0),faceMass=Array(squares.length).fill(0);
  let bad=0,Z=0,distinctMass=0,diff=0,faceTests=0;
  for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const b=colors[edge[x][i]],z=aw[i]*aw[j];
    if(b!==colors[edge[x^(1<<j)][i]])bad+=z;
    if(i!==j&&b===colors[edge[x][j]])mono[sq[x][i][j]]+=z;
  }
  for(let id=0;id<n**m;id++){
    let t=id,prob=1;const I=[];
    for(let j=0;j<m;j++){const u=t%n;t=Math.floor(t/n);I.push(u);prob*=aw[u];}
    const distinct=new Set(I).size===m,sc=[];
    for(let x=0;x<N;x++){
      const b=colors[edge[x][I[0]]];
      sc[x]=I.every(i=>colors[edge[x][i]]===b)?(P*L/Math.max(K,alpha[x][b]))**(m-1):0;
      check(Number.isInteger(sc[x]),'integral change of measure');
    }
    for(let x=0;x<N;x++)for(let z=0;z<2**m;z++){
      let y=x;for(let u=0;u<m;u++)if((z>>u)&1)y^=1<<I[u];
      const mass=prob*sc[x];Z+=mass;diff+=prob*Math.abs(sc[x]-sc[y]);
      for(const i of I)allRootMass[edge[x][i]]+=mass;
      if(!distinct)continue;distinctMass+=mass;
      for(const i of I)newEdgeMass[edge[y][i]]+=mass;
      for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){faceMass[sq[y][I[i]][I[j]]]+=mass;faceTests++;}
    }
  }
  const den=N*P**m*2**m*D,ZW=Q(Z,den),Dd=Q(distinctMass,den),actualTransport=Q(diff,den),eps=Q(bad,N*P**2),
    M=Q(P**(m-1),K**(m-1)),E=mul(Q(m*(m-1)*P**(m-1)*(K+2*P),2*K**m),eps),
    rare=Q(r*K,P),repeat=sub(ZW,Dd);
  check(le(sub(Q(1),rare),ZW)&&le(ZW,Q(1)),'cutoff total mass');
  check(le(actualTransport,E),'derived influence transport');
  const collision=mul(M,Q(Psum*Math.max(...aw),P));
  check(le(repeat,collision),'weighted repeat bound');
  let graphs=0,positive=0,positiveCovered=0;
  for(const [H,flags]of valid){
    let old=0,rw=0,nw=0,vac=0,mon=0;
    for(let a=0;a<edgeAxis.length;a++)if((H>>a)&1){old+=2*aw[edgeAxis[a]];rw+=allRootMass[a];nw+=newEdgeMass[a];}
    for(let a=0;a<flags.length;a++)if(!flags[a]){vac+=faceMass[a];mon+=mono[a];}
    const p=Q(old,N*P),rp=Q(rw,den*m),pf=Q(nw,den*m),vf=Q(vac,den*Psum),delta=Q(mon,N*P**2);
    check(le(sub(p,rare),rp),'root marginal');
    check(le(sub(sub(rp,repeat),actualTransport),pf),'whole face density');
    check(le(vf,add(mul(M,delta),actualTransport)),'whole face vacancy');
    const excess=sub(mul(Q(2),pf),Dd);
    if(excess[0]>0n){check(le(mul(excess,excess),mul(Dd,add(Q(distinctMass,den*m),vf))),'weighted signed Gram');positive++;}
    const keep=sub(pf,mul(Q(Psum*2**(m-2)),vf));
    if(keep[0]>0n){
      const best=m===2?Q(Math.max(...flags),4):flags.every(x=>x>0)?Q(edgeAxis.reduce((z,_,i)=>z+((H>>i)&1),0),edgeAxis.length):Q(0);
      check(le(keep,mul(Dd,best)),'actual best covered restriction');positiveCovered++;
    }
    graphs++;
  }
  return {graphs,positive,positiveCovered,faceTests,zeroTransport:eq(actualTransport,Q(0))?1:0};
}
function run(){
  let seed=91823,fixtures=0,comparisons=0,positiveGram=0,positiveCovered=0,rootedPairs=0,zeroTransport=0;
  for(const n of [2,3]){
    const G=geometry(n),palettes=[];
    if(n===2){for(let b=0;b<16;b++)palettes.push(Array.from({length:4},(_,j)=>(b>>j)&1));}
    else{
      palettes.push(G.edgeAxis.map(()=>0),G.edgeAxis.map(i=>i%2),G.edgeAxis.slice());
      for(let k=0;k<12;k++)palettes.push(G.edgeAxis.map(()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%3;}));
    }
    for(const palette of palettes)for(const w of (n===2?[[1,1],[1,2]]:[[1,1,1],[1,1,2]]))
    for(let m=2;m<=n;m++)for(const cutoff of [1,2]){
      const v=fixture(G,palette,1+Math.max(...palette),w,m,cutoff);
      fixtures++;comparisons+=v.graphs;positiveGram+=v.positive;positiveCovered+=v.positiveCovered;rootedPairs+=v.faceTests;zeroTransport+=v.zeroTransport;
    }
  }
  return {fixtures,graphInequalityCases:comparisons,positiveSignedExcessChecks:positiveGram,positiveCoveredRestrictionChecks:positiveCovered,rootedTuplePairReads:rootedPairs,zeroTransportFixtures:zeroTransport};
}
function endpointColors(){
  let configurations=0,stable=0;
  for(const r of [2,3])for(let k=0;k<r**8;k++){
    let a=k;const A=Array.from({length:4},()=>[]);for(let x=0;x<4;x++)for(let i=0;i<2;i++){A[x][i]=a%r;a=Math.floor(a/r);}
    const flag=A.map((p,x)=>[Math.min(p[0],A[x^1][0]),Math.min(p[1],A[x^2][1])]);
    let raw=0,smooth=0,bad=0,newBad=0;
    for(let x=0;x<4;x++){
      raw+=+(A[x][0]!==A[x^2][0])+ +(A[x][1]!==A[x^1][1]);
      smooth+=+(flag[x][0]!==flag[x^2][0])+ +(flag[x][1]!==flag[x^1][1]);
      bad+=+(A[x][0]===A[x][1]);newBad+=+(flag[x][0]===flag[x][1]);
    }
    check(smooth<=2*raw,'endpoint color transverse cost');
    check(newBad<=4*bad+2*raw,'endpoint colors on a fully empty square');
    if(raw===0){stable++;check(newBad===0||bad>0,'stable minimum equality yields a common root');}
    configurations++;
  }
  return {configurations,stable};
}
function squareColorGram(){
  let count=0,tight=0;
  for(const r of [2,3])for(let code=0;code<r**8;code++){
    let val=code;const C=Array.from({length:4},()=>Array.from({length:2},()=>{const n=val%r;val=Math.floor(val/r);return n;}));
    let cost=0,match=0;
    for(let x=0;x<4;x++){cost+=+(C[x][0]!==C[x^2][0])+ +(C[x][1]!==C[x^1][1]);match+=+(C[x][0]===C[x][1]);}
    const dot=Array.from({length:4},(_,x)=>[0,1].reduce((s,u)=>s+[0,1].reduce((z,v)=>z+ +(C[x^u][0]===C[x^(2*v)][1]),0),0));
    for(let H=0;H<15;H++){
      let gram=0,raw=0;
      for(let x=0;x<4;x++){const sign=(((H>>(x>>1))&1)===((H>>(2+(x&1)))&1))?1:-1;gram+=sign*dot[x];raw+=sign;}
      const err=Math.abs(gram-raw*match);check(err<=2*cost,'sharp signed same-color comparison');
      if(err>0&&err===2*cost)tight++;
      if(r===2&&code===1&&H===1)check(err===4&&cost===2,'one-edge sharp witness');
      count++;
    }
  }
  return {localSignedTests:count,nonzeroTight:tight};
}
function fractionalMarkTests(){
  const g=geometry(3),weights=[1,1,2],P=4,L=840;
  let seed=42,tests=0,taggedEmpty=0,cutoffTests=0,positiveCutoff=0;
  for(let rep=0;rep<10;rep++){
    const H=g.valid[(389*rep+331)%g.valid.length][0];
    const T=Array.from({length:8},()=>Array.from({length:3},()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%3;}));
    for(let m=2;m<=4;m++)for(let b=1;b<=2;b++)for(let cut=1;cut<=8;cut++)for(let x=0;x<8;x++){
      const A=T[x].reduce((s,u,i)=>s+u*weights[i],0),F=(2*P*L/Math.max(cut,A))**(m-b);
      const q=i=>(H>>g.edge[x][i])&1;
      const emp=(i,j)=>i!==j&&g.squares[g.sq[x][i][j]].every(e=>!((H>>e)&1));
      let Z=0,R=0,V=0;
      for(let k=0;k<3**m;k++){
        let v=k,prod=1;const I=[];
        for(let n=0;n<m;n++){const i=v%3;v=Math.floor(v/3);I.push(i);prod*=weights[i]*T[x][i];}
        Z+=prod;R+=prod*q(I[0]);V+=prod*emp(I[0],I[1]);
      }
      let R0=0,V0=0;
      for(let i=0;i<3;i++){
        R0+=weights[i]*T[x][i]*q(i);
        for(let j=0;j<3;j++)V0+=weights[i]*weights[j]*T[x][i]*T[x][j]*emp(i,j);
      }
      const scale=BigInt(F);
      check(BigInt(Z)*scale===BigInt(A)**BigInt(m)*scale,'b-tilt root mass');
      check(BigInt(R)*scale===BigInt(R0)*BigInt(A)**BigInt(m-1)*scale,'b-tilt retained score');
      check(BigInt(V)*scale===BigInt(V0)*BigInt(A)**BigInt(m-2)*scale,'b-tilt rooted vacancy score');
      const den=BigInt(2*P)**BigInt(m)*BigInt(L)**BigInt(m-b),uncutDen=BigInt(2*P)**BigInt(b);
      const list=[[Z,A**b],[R,R0*A**(b-1)]];
      if(b===2)list.push([V,V0]);
      const cap=Q(BigInt(cut)**BigInt(b),uncutDen);
      for(const [score,uncut] of list){
        const loss=sub(Q(uncut,uncutDen),Q(BigInt(score)*scale,den));
        check(le(Q(0),loss)&&le(loss,cap),'normalized b-specific cutoff error');
        if(A>=cut)check(eq(loss,Q(0)),'no deficit above cutoff');
        if(loss[0]>0n)positiveCutoff++;
        cutoffTests++;
      }
      tests++;if(V>0)taggedEmpty++;
    }
  }
  return {fractionalRootTests:tests,positiveVacancyScores:taggedEmpty,normalizedCutoffTests:cutoffTests,strictlyPositiveCutoffLoss:positiveCutoff};
}
function endpointMarkProducts(){
  let assignments=0, strict=0, edgeChecks=0;
  for(let word=0;word<3**8;word++){
    let code=word;
    const h=Array.from({length:2},()=>Array.from({length:4},()=>{const z=code%3;code=Math.floor(code/3);return z;}));
    let original=0,symmetric=0,variation=0;
    for(let x=0;x<4;x++){
      original+=4*h[0][x]*h[1][x];
      symmetric+=(h[0][x]+h[0][x^1])*(h[1][x]+h[1][x^2]);
      variation+=4*(Math.abs(h[0][x]-h[0][x^2])+Math.abs(h[1][x]-h[1][x^1]));
    }
    check(Math.abs(original-symmetric)<=variation,'fractional second-moment transport on a square');
    if(original!==symmetric)strict++;
    for(let i=0;i<2;i++)for(let row=0;row<4;row++){
      let before=0,after=0;
      for(let x=0;x<4;x++){
        const retained=(row>>((x>>(1-i))&1))&1;
        before+=2*retained*h[i][x];
        after+=retained*(h[i][x]+h[i][x^(1<<i)]);
      }
      check(before===after,'retained edge is invariant under symmetrizing its mark');edgeChecks++;
    }
    assignments++;
  }
  return {assignments,changedSecondMoments:strict,edgeChecks};
}
console.log(JSON.stringify({...run(),endpointColors:endpointColors(),signedGram:squareColorGram(),fractionalMarks:fractionalMarkTests(),endpointMarkProducts:endpointMarkProducts()},null,2));
