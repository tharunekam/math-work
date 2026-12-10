#!/usr/bin/env node
function audit(){
  const assert=(p,m)=>{if(!p)throw Error(m)};
  const sum=a=>a.reduce((s,x)=>s+x,0);
  const range=n=>Array.from({length:n},(_,i)=>i);
  const mat=(n,m,f)=>range(n).map(i=>range(m).map(j=>f(i,j)));
  const tr=A=>mat(A[0].length,A.length,(i,j)=>A[j][i]);
  const mul=(A,B)=>{const T=tr(B);return A.map(row=>T.map(col=>row.reduce((s,x,i)=>s+x*col[i],0)))};
  const sub=(A,I,J)=>I.map(i=>J.map(j=>A[i][j]));
  const eq=(A,B)=>JSON.stringify(A)===JSON.stringify(B);
  const nz=A=>A.some(row=>row.some(x=>x!==0));
  const counters={genuineGraphs:0,coveredPairs:0,negativeSupportRows:0,positiveEdges:0,labelChecks:0,zeroRows:0,matrixControls:0,nonzeroOldDefect:0,nonzeroCrossDefect:0,nonzeroNewDefect:0,binaryRowTests:0,binaryRowSuccesses:0,arithmeticThresholds:0};
  const examples=[];
  function actualGraph(a,blocks,isolates){
    // Disjoint signed four-block trades, realized by private common neighbors.
    const c=4*a*blocks+isolates, m=2*blocks+c, left=c+m;
    const labels=range(c).map(i=>i<4*a*blocks?[2*Math.floor(i/(4*a))+(Math.floor(i/a)%4>=2?1:0),2*blocks+i]:[2*blocks+i,(2*blocks+i+1)%m]);
    // Give extra zero vertices labels distinct from one another; sharing is permitted.
    const desired=mat(c,c,(i,j)=>{
      if(i===j||i>=4*a*blocks||j>=4*a*blocks||Math.floor(i/(4*a))!==Math.floor(j/(4*a)))return 0;
      const x=Math.floor(i/a)%4,y=Math.floor(j/a)%4;
      if((x===0&&y===1)||(x===1&&y===0)||(x===2&&y===3)||(x===3&&y===2))return 1;
      if((x===0&&y===2)||(x===2&&y===0)||(x===1&&y===3)||(x===3&&y===1))return -1;
      return 0;
    });
    const commonLabel=(i,j)=>labels[i].filter(x=>labels[j].includes(x)).length;
    const adj=range(left).map(()=>new Set());
    const covered=new Set();
    const key=(i,j)=>Math.min(i,j)*left+Math.max(i,j);
    function right(neighbors){
      const v=adj.length;adj.push(new Set(neighbors));
      for(const i of neighbors)adj[i].add(v);
      for(let k=0;k<neighbors.length;k++)for(let l=k+1;l<neighbors.length;l++){
        const p=key(neighbors[k],neighbors[l]);assert(!covered.has(p),"duplicate left pair");covered.add(p);
      }
      return v;
    }
    const H=[];
    for(let b=0;b<blocks;b++)for(const [x,y] of [[0,3],[1,2]])for(let i=0;i<a;i++)for(let j=0;j<a;j++)H.push(right([4*a*b+x*a+i,4*a*b+y*a+j]));
    for(let i=4*a*blocks;i<c;i++)for(let k=0;k<a;k++)H.push(right([i]));
    for(let i=0;i<left;i++)for(let j=i+1;j<left;j++){
      let leave;
      if(j<c)leave=commonLabel(i,j)-desired[i][j];
      else if(i<c)leave=labels[i].includes(j-c)?1:0;
      else leave=0;
      assert(leave===0||leave===1,"binary requested leave");
      if(covered.has(key(i,j)))assert(!leave,"hub coverage conflicts");
      else if(!leave)right([i,j]);
    }
    // Actual simple bipartite graph: check all codegrees, not just specified pairs.
    const seen=new Set(),n=adj.length;
    for(let v=0;v<n;v++){
      const nb=[...adj[v]];
      for(let i=0;i<nb.length;i++)for(let j=i+1;j<nb.length;j++){
        const u=nb[i],w=nb[j],p=Math.min(u,w)*n+Math.max(u,w);
        assert(!seen.has(p),"actual C4");seen.add(p);counters.coveredPairs++;
      }
    }
    const cd=(i,j)=>[...adj[i]].filter(v=>adj[j].has(v)).length;
    const R=mat(m,c,(b,i)=>Number(cd(c+b,i)===0));
    assert(R.every((row,b)=>row.every((x,i)=>x===Number(labels[i].includes(b)))),"actual labels");
    const E=mat(c,c,(i,j)=>i===j?0:sum(R.map(row=>row[i]*row[j]))-Number(cd(i,j)===0));
    assert(eq(E,desired),"actual signed defect");
    const X=H.map(h=>range(c).map(i=>Number(adj[h].has(i))));
    assert(!nz(mul(X,E)),"kernel");assert(E.every(row=>sum(row)===0),"balanced");
    const Z=range(c).filter(i=>E[i].some(x=>x!==0)),r=Z.length-(2*a+1);
    const P=E.map(row=>range(c).filter(i=>row[i]>0)),N=E.map(row=>range(c).filter(i=>row[i]<0));
    assert(4*r>=a&&Z.length>=2*a+1+Math.ceil(a/4),"gap");
    for(const i of Z){
      assert(N[i].length>=a&&P[i].length>=a,"sign supports");counters.negativeSupportRows++;
      for(const u of P[i]){assert(N[i].filter(v=>N[u].includes(v)).length<=r,"positive edge common-negative bound");counters.positiveEdges++}
    }
    for(const row of R){assert(sum(Z.map(i=>row[i]))<=2*r+1,"label bound");counters.labelChecks++}
    assert(sum(E.flat().map(x=>Math.max(-x,0)))>=a*Z.length,"negative mass");
    counters.genuineGraphs++;counters.zeroRows+=c-Z.length;
    if(a===1||a===8)examples.push({a,blocks,isolates,order:n,support:Z.length,negativeMass:sum(E.flat().map(x=>Math.max(-x,0)))});
  }
  for(let a=1;a<=10;a++)for(const [b,z] of [[1,0],[1,2],[2,0]])actualGraph(a,b,z);
  function polarity(q){
    const pts=[];for(let x=0;x<q;x++)for(let y=0;y<q;y++)pts.push([1,x,y]);
    for(let x=0;x<q;x++)pts.push([0,1,x]);pts.push([0,0,1]);
    return mat(pts.length,pts.length,(i,j)=>{const [x,y,z]=pts[i],[u,v,w]=pts[j];return Number((x*w+z*u-2*y*v)%q===0)});
  }
  // Integer matrix controls, not saturated simple graph witnesses. Start from a
  // projective polarity matrix and a reversible two-loop trade.
  for(const D of [3,5,7,11]){
    const original=polarity(D),n=original.length;
    const abs=range(n).filter(i=>original[i][i]===1),[u,v]=abs;
    assert(!original[u][v],"absolute pair");
    for(const traded of [false,true]){
      const B=original.map(row=>row.slice());
      if(traded){B[u][u]=B[v][v]=0;B[u][v]=B[v][u]=1}
      const BB=mul(B,B),Delta=mat(n,n,(i,j)=>BB[i][j]-1-(i===j?D:0));
      const zero=range(n).filter(i=>!Delta[i].some(x=>x!==0));
      const supp=range(n).filter(i=>Delta[i].some(x=>x!==0));
      const cand=traded?supp:range(Math.min(n,8));let count=0;
      const sets=cand.map(i=>[i]);
      for(let i=0;i<cand.length;i++)for(let j=i+1;j<cand.length;j++)sets.push([cand[i],cand[j]]);
      for(const J of sets){
        if(count>=12)break;
        const M=J.map((x,k)=>zero.find(i=>!J.includes(i)&&J.every((j,l)=>B[i][j]===Number(k===l))));
        if(M.some(i=>i===undefined)||new Set(M).size!==M.length)continue;
        const H=zero.filter(i=>!J.includes(i)&&!M.includes(i)&&J.every(j=>B[i][j]===0));
        const C=range(n).filter(i=>!J.includes(i)&&!M.includes(i)&&!H.includes(i));
        if(!C.length||!H.length)continue;
        const old=[...H,...M,...C],A=sub(B,old,old),K=sub(B,old,J),S=sub(B,M,C),X=sub(B,H,C);
        const E=sub(Delta,C,C),Eold=sub(Delta,old,old);
        assert(eq(Eold,mat(old.length,old.length,(i,j)=>i>=H.length+M.length&&j>=H.length+M.length?E[i-H.length-M.length][j-H.length-M.length]:0)),"old support");
        const AK=mul(A,K),Q=mat(M.length,J.length,(i,j)=>1-AK[H.length+i][j]);
        assert(eq(Q,sub(B,J,J)),"new block extracted");
        const KQ=mul(K,Q),F=mat(old.length,J.length,(i,j)=>1-AK[i][j]-KQ[i][j]);
        assert(!nz(mul(X,E)),"actual matrix kernel");
        const ES=mul(E,tr(S)),G=mul(S,ES);
        assert(eq(F,mat(old.length,J.length,(i,j)=>i>=H.length+M.length?ES[i-H.length-M.length][j]:0)),"cross congruence");
        assert(eq(G,sub(Delta,J,J)),"new congruence");
        counters.matrixControls++;counters.nonzeroOldDefect+=Number(nz(E));counters.nonzeroCrossDefect+=Number(nz(F));counters.nonzeroNewDefect+=Number(nz(G));count++;
      }
    }
  }
  // Exhaustive bounded integer rows: sum and squared norm both two.
  for(let n=1;n<=6;n++){
    const row=range(n).map(()=>-2);
    for(let j=0;j<5**n;j++){
      let k=j;for(let i=0;i<n;i++){row[i]=k%5-2;k=Math.floor(k/5)}
      counters.binaryRowTests++;
      if(sum(row)===2&&sum(row.map(x=>x*x))===2){assert(row.every(x=>x===0||x===1),"binary row");counters.binaryRowSuccesses++}
    }
  }
  for(let a=1;a<=100000;a++){
    const D=2*a+1,s=D+Math.ceil(a/4),p=a*s;
    assert(4*(s-D)>=a&&4*(s-D-1)<a&&p>=a*D,"threshold");counters.arithmeticThresholds++;
  }
  return {...counters,examples,passed:true,scope:"Constructed genuine C4-free graphs test the signed support lemma, not the full saturated high-mean degree profile. Polarity/trade controls test the rectangular matrix identities with different partitions."};
}
console.log(JSON.stringify(audit(),null,2));
