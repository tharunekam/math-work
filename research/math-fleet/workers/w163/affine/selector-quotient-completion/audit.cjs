"use strict";
function audit() {
  let seed=0x163512, count={cases:0,zeroCut:0,nonemptyK:0,nonzeroResidual:0,nontrivialClasses:0,schurPairs:0,rankChecks:0,separatorChecks:0,codeCuts:0,arbitraryCuts:0,halfRankChecks:0,highDeficiency:0,localDensityChecks:0,localDualCases:0,localDualCuts:0,shortDualWords:0,noShortDualCases:0,localDeficiencySavings:0,positiveLocalDeficiencySavings:0,shortDualEnlargedCuts:0};
  function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
  function ok(x,msg){if(!x)throw Error(msg);}
  function dot(a,b){let x=a&b,p=0;while(x){p^=1;x&=x-1;}return p;}
  const ids=n=>Array.from({length:n},(_,i)=>i);
  const mat=(n,m,f=()=>0)=>ids(n).map(i=>ids(m).map(j=>f(i,j)));
  const sub=(A,I,J)=>I.map(i=>J.map(j=>A[i][j]));
  const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>v^B[i][j]));
  const tr=A=>mat(A.length?A[0].length:0,A.length,(i,j)=>A[j][i]);
  function mul(A,B){return mat(A.length,B.length?B[0].length:0,(i,j)=>A[i].reduce((s,x,h)=>s^(x&B[h][j]),0));}
  function piv(A){
    const a=A.map(r=>r.slice()), p=ids(a.length), R=[],T=[];
    if(!a.length)return {r:0,R,T};
    let h=0;
    for(let j=0;j<a[0].length&&h<a.length;j++){
      let i=h;while(i<a.length&&!a[i][j])i++;if(i===a.length)continue;
      [a[h],a[i]]=[a[i],a[h]];[p[h],p[i]]=[p[i],p[h]];
      for(let l=h+1;l<a.length;l++)if(a[l][j])for(let z=j;z<a[l].length;z++)a[l][z]^=a[h][z];
      R.push(p[h]);T.push(j);h++;
    }
    return {r:h,R,T};
  }
  const rank=A=>piv(A).r;
  function inverse(A){
    const n=A.length,a=A.map((r,i)=>r.concat(ids(n).map(j=>+(i===j))));
    for(let j=0;j<n;j++){let i=j;while(i<n&&!a[i][j])i++;ok(i<n,"inverse");[a[i],a[j]]=[a[j],a[i]];for(let l=0;l<n;l++)if(l!==j&&a[l][j])for(let z=j;z<2*n;z++)a[l][z]^=a[j][z];}
    return a.map(r=>r.slice(n));
  }
  const eq=(A,B)=>JSON.stringify(A)===JSON.stringify(B);
  function half(A){
    let D=A.map(r=>r.slice()),N=mat(A.length,A.length),r=rank(D);
    while(true){
      let i=-1,j=-1;
      for(let u=0;u<D.length&&i<0;u++)for(let v=u+1;v<D.length;v++)if(D[u][v]){i=u;j=v;break;}
      if(i<0)break;
      const U=D.map(row=>row[i]),V=D.map(row=>row[j]),P=mat(D.length,D.length,(u,v)=>U[u]&V[v]),old=rank(D);
      D=add(D,add(P,tr(P)));N=add(N,P);ok(rank(D)===old-2,"alternating elimination");count.halfRankChecks++;
    }
    ok(eq(add(N,tr(N)),A)&&2*rank(N)<=r,"half-rank correction");return N;
  }
  function run(labels,sizes,d,A){
    count.cases++;if(labels.length-d>=6)count.highDeficiency++;
    const b=labels.length,block=sizes.flatMap((s,i)=>Array(s).fill(i)),n=block.length,I=ids(n);
    const cv=(x,J=I)=>[J.filter(i=>dot(labels[block[i]],x)),J.filter(i=>!dot(labels[block[i]],x))];
    let k=-1,x0=0,R=[],T=[];
    for(let x=0;x<(1<<d);x++){
      const [X,Y]=cv(x),p=piv(sub(A,X,Y));count.codeCuts++;
      if(p.r>k){k=p.r;x0=x;R=p.R.map(i=>X[i]);T=p.T.map(i=>Y[i]);}
    }
    if(!k){count.zeroCut++;ok(I.every(i=>I.every(j=>block[i]===block[j]||!A[i][j])),"zero cut");return;}
    const D=sub(A,R,T);ok(rank(D)===k,"pivot determinant");
    const S=new Set([0]);for(const i of R.concat(T)){for(const z of [...S])S.add(z^labels[block[i]]);}
    const m=S.size;
    const multiplicities=new Map();for(const l of labels){const key=Math.min(...[...S].map(z=>l^z));multiplicities.set(key,(multiplicities.get(key)||0)+1);}const h=Math.max(...multiplicities.values());
    const H=I.filter(i=>S.has(labels[block[i]])),K=I.filter(i=>!S.has(labels[block[i]]));
    const Hblocks=new Set(H.map(i=>block[i]));
    ok(Hblocks.size<=m&&m<=2**(2*k),"span size");
    const cls=i=>Math.min(...[...S].map(s=>s^labels[block[i]]));
    const rho=i=>rank(sub(A,I.filter(j=>block[j]===i),I.filter(j=>block[j]!==i)));
    for(let i=0;i<b;i++) {ok(rho(i)<=2*k,"singleton bound");count.rankChecks++;}
    const CH=mat(n,n,(i,j)=>block[i]!==block[j]&&(Hblocks.has(block[i])||Hblocks.has(block[j]))?A[i][j]:0);
    ok(rank(CH)<=2*[...Hblocks].reduce((s,i)=>s+rho(i),0)&&rank(CH)<=4*m*k,"H incident rank");count.rankChecks++;
    let C=CH,rankL=0,rankN=0,rankRes=0;
    if(K.length){
      count.nonemptyK++;
      const L=mul(mul(sub(A,K,T),inverse(D)),sub(A,R,K));
      rankL=rank(L);ok(rankL<=k,"Schur rank");
      for(let i=0;i<K.length;i++)for(let j=0;j<K.length;j++)if(cls(K[i])!==cls(K[j])){
        ok(L[i][j]===A[K[i]][K[j]],"off-class Schur identity");count.schurPairs++;
        if(i<j){let found=false;for(let y=0;y<(1<<d);y++)if([...S].every(s=>!dot(s,y))&&dot(labels[block[K[i]]],x0^y)&&!dot(labels[block[K[j]]],x0^y)){found=true;break;}ok(found,"pivot-preserving separator");count.separatorChecks++;}
      }
      const N=half(add(L,tr(L)));rankN=rank(N);
      const C0=add(L,N);ok(eq(C0,tr(C0))&&rank(C0)<=2*k,"symmetric low-rank correction");
      const Res=mat(K.length,K.length,(i,j)=>block[K[i]]!==block[K[j]]?A[K[i]][K[j]]^C0[i][j]:0);
      ok(Res.every((r,i)=>r.every((v,j)=>!v||cls(K[i])===cls(K[j]))),"residual class support");
      rankRes=rank(Res);if(rankRes)count.nonzeroResidual++;
      const groups=new Map();K.forEach((v,i)=>{const g=cls(v);if(!groups.has(g))groups.set(g,[]);groups.get(g).push(i);});
      let total=0,sumRow=0;
      for(const g of groups.values()){
        const bs=[...new Set(g.map(i=>block[K[i]]))];ok(bs.length<=m,"class size");if(bs.length>1)count.nontrivialClasses++;
        let cutSum=0;for(let x=0;x<(1<<d);x++)cutSum+=rank(sub(Res,g.filter(i=>dot(labels[block[K[i]]],x)),g.filter(i=>!dot(labels[block[K[i]]],x))));
        total+=cutSum;
        for(const i of bs){const rr=rank(sub(Res,g.filter(j=>block[K[j]]===i),g.filter(j=>block[K[j]]!==i)));sumRow+=rr;ok(rr*(1<<d)<=2*cutSum,"residual singleton averaging");count.rankChecks++;}
      }
      ok(total<=3*k*(1<<d),"residual total expected cut");ok(rankRes<=sumRow&&sumRow*(1<<d)<=2*m*total,"residual rank budget");count.rankChecks+=2;
      C=add(CH,mat(n,n,(i,j)=>{let a=K.indexOf(i),b=K.indexOf(j);return a<0||b<0?0:C0[a][b]^Res[a][b];}));
    }
    ok(eq(C,tr(C))&&I.every(i=>I.every(j=>block[i]===block[j]||C[i][j]===A[i][j])),"completion exactness");
    ok(rank(C)<=rank(CH)+rankL+rankN+rankRes&&rank(C)<=(10*m+2)*k,"final rank bound");count.rankChecks+=2;
    ok(h<=m&&rank(CH)<=4*h*k&&rankRes<=6*h*k&&rank(C)<=(10*h+2)*k,"actual quotient multiplicity bound");count.localDensityChecks++;
    if(b<=9){
      count.localDualCases++;
      const short=[];
      for(let mask=1;mask<(1<<b);mask++){const w=ids(b).filter(i=>(mask>>i)&1);if(w.length<=2*k+2&&w.reduce((a,i)=>a^labels[i],0)===0)short.push(ids(b).map(i=>(mask>>i)&1));}
      count.shortDualWords+=short.length;
      const sp=piv(short),deleted=new Set(sp.T),dimE=rank(labels.map(l=>ids(d).map(j=>(l>>j)&1))),def=b-dimE;
      ok(sp.r<=def&&short.every(row=>sp.T.some(i=>row[i])),"information set hits short dual words");
      if(!short.length)count.noShortDualCases++;
      if(sp.r<def){count.localDeficiencySavings++;if(sp.r)count.positiveLocalDeficiencySavings++;}
      let enlargedMax=0;
      for(let mask=0;mask<(1<<b);mask++)if(short.every(row=>row.reduce((z,v,i)=>z^(v&((mask>>i)&1)),0)===0)){
        const X=I.filter(i=>(mask>>block[i])&1),Y=I.filter(i=>!((mask>>block[i])&1));enlargedMax=Math.max(enlargedMax,rank(sub(A,X,Y)));count.shortDualEnlargedCuts++;
      }
      ok(enlargedMax===k,"short-check enlargement preserves exact max cut rank");
      const left=ids(b).filter(i=>!deleted.has(i)),coords=I.filter(i=>!deleted.has(block[i]));
      for(let mask=0;mask<(1<<left.length);mask++){const chosen=new Set(left.filter((v,j)=>(mask>>j)&1)),X=coords.filter(i=>chosen.has(block[i])),Y=coords.filter(i=>!chosen.has(block[i]));ok(rank(sub(A,X,Y))<=k,"short-dual removal restores arbitrary cut bound");count.localDualCuts++;}
    }
    if(b<=7)for(let z=0;z<(1<<b);z++){const X=I.filter(i=>(z>>block[i])&1),Y=I.filter(i=>!((z>>block[i])&1));ok(rank(sub(A,X,Y))<=rank(C),"arbitrary cut bound");count.arbitraryCuts++;}
  }
  function matrix(sizes,kind,edges=[]){
    const n=sizes.reduce((a,b)=>a+b,0),A=mat(n,n),block=sizes.flatMap((s,i)=>Array(s).fill(i));
    const u=ids(n).map(()=>rnd(2)),v=ids(n).map(()=>rnd(2));
    for(let i=0;i<n;i++)for(let j=i;j<n;j++){let z=kind===0?rnd(2):kind===1?u[i]&u[j]:kind===2?(u[i]&u[j])^(v[i]&v[j]):0;if(edges.some(([a,b])=>(block[i]===a&&block[j]===b)||(block[i]===b&&block[j]===a)))z^=1;A[i][j]=A[j][i]=z;}return A;
  }
  for(let s=1;s<16;s++){const labels=ids(4).filter(i=>(s>>i)&1),b=labels.length,e=b*(b-1)/2;for(let m=0;m<(1<<e);m++){const A=mat(b,b);let h=0;for(let i=0;i<b;i++)for(let j=i+1;j<b;j++)A[i][j]=A[j][i]=(m>>h++)&1;run(labels,ids(b).map(()=>1),2,A);}}
  for(let z=0;z<270;z++){const d=2+rnd(5),b=Math.min(2**d,3+rnd(15)),labels=[];while(labels.length<b){const x=rnd(2**d);if(!labels.includes(x))labels.push(x);}const sizes=ids(b).map(()=>1+rnd(3));const kind=z%3;run(labels,sizes,d,matrix(sizes,kind));}
  for(let z=0;z<90;z++){const d=5+(z%2),labels=[0,1,4,6,8,11];while(labels.length<12+(z%5)){const x=rnd(2**d);if(!labels.includes(x))labels.push(x);}const sizes=ids(labels.length).map(()=>1+rnd(3));run(labels,sizes,d,matrix(sizes,3,[[0,1],[2,3],[4,5]]));}
  // Distinct local and total deficiency: only one of two independent dual
  // relations has weight <= 4 in the second explicit code.
  run([1,2,4,8,16,32,63],Array(7).fill(1),6,mat(7,7,()=>1));
  run([1,2,3,4,8,16,32,64,124],Array(9).fill(1),7,mat(9,9,()=>1));
  ok(count.positiveLocalDeficiencySavings>0,"nonvacuous local-vs-global deficiency separation");
  // Exercise the half-rank correction independently: actual quotient cases above
  // happened to have symmetric L, so this separate exhaustive test is necessary.
  for(let n=1;n<=5;n++){const e=n*(n-1)/2;for(let mask=0;mask<(1<<e);mask++){let h=0;const D=mat(n,n);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=(mask>>h++)&1;half(D);}}
  ok(count.halfRankChecks>0,"nonvacuous alternating correction");
  ok(count.nonzeroResidual>0&&count.nontrivialClasses>0&&count.separatorChecks>0,"nonvacuous coverage");
  return count;
}
console.log(JSON.stringify(audit()));
