const report = (function audit(){
 const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 function maximumMatchings(p,q,g){
   let best=-1,out=[];
   function rec(i,used,m,k){if(i===p){if(k>best){best=k;out=[]}if(k===best)out.push([m,used]);return}
     rec(i+1,used,m,k);
     for(let j=0;j<q;j++){let b=1<<(i*q+j);if((g&b)&&!(used&(1<<j)))rec(i+1,used|(1<<j),m|b,k+1)}}
   rec(0,0,0,0);return [best,out]
 }
 const result={graphs:0,rectangles:0,rightHallChecks:0,edgeDisjointFeasible:0,rightDisjointFeasible:0,edgewiseButNotCoordinated:0,signings:0,uniformEquivalences:0,C4Signings:0,C4UniformSafe:0,C4FullSafe:0};
 for(let p=1;p<=4;p++)for(let q=1;q<=4;q++){
   const all=(1<<(p*q))-1,P=(1<<p)-1,Q=(1<<q)-1,rect=[],N=[];
   for(let A=0;A<=P;A++){N[A]=0;for(let i=0;i<p;i++)if(A>>i&1)N[A]|=Q<<(i*q);
    for(let D=0;D<=Q;D++){let mask=0;for(let i=0;i<p;i++)if(A>>i&1)mask|=D<<(i*q);rect.push([A,D,mask,pop(A)+pop(D)])}}
   for(let g=0;g<=all;g++){
     result.graphs++;const [m,M]=maximumMatchings(p,q,g);const r=p+q-m;
     let ed=false,rd=false;for(const [e,s] of M){for(const [f,t] of M){if((e&f)===0)ed=true;if((s&t)===0)rd=true;if(ed&&rd)break}if(ed&&rd)break}
     let cut=true,hall=true;
     for(const [A,D,mask,sz] of rect){result.rectangles++;if(pop(g&mask)<2*(sz-r))cut=false}
     for(let A=0;A<=P;A++){let nr=0;for(let i=0;i<p;i++)if(A>>i&1)nr|=(g>>(i*q))&Q;result.rightHallChecks++;if(pop(nr)<2*(m-p+pop(A)))hall=false}
     if(cut!==ed||hall!==rd)throw Error(`cut mismatch ${p} ${q} ${g}`);
     if(ed)result.edgeDisjointFeasible++;if(rd)result.rightDisjointFeasible++;if(ed&&!rd)result.edgewiseButNotCoordinated++;
     if(p<=3&&q<=3){let seen=false;for(let c=g;;c=(c-1)&g){result.signings++;let [m0]=maximumMatchings(p,q,g^c),[m1]=maximumMatchings(p,q,c);const safe=m0===m&&m1===m;const direct=M.some(([e])=>(e&c)===0)&&M.some(([e])=>(e&c)===e);if(safe!==direct)throw Error("uniform sign mismatch");result.uniformEquivalences++;seen||=safe;if(c===0)break}if(seen!==ed)throw Error("existential signing mismatch")}
   }
 }
 // Direct independent-set enumeration of the actual six-vertex augmented C4.
 for(let signs=0;signs<16;signs++){
  result.C4Signings++;
  const E=(x,u)=>signs>>(2*x+u)&1;
  const verts=[[0,0],[0,1],[1,0],[1,1],[2,0],[3,0]];
  const adj=([x,i],[y,j])=>x<2&&y<2?i!==j&&![0,1].some(u=>E(x,u)===i&&E(y,u)===j):x<2?E(x,y-2)===i:y<2?E(y,x-2)===j:false;
  let rank=0;for(let S=0;S<64;S++){let independent=true;for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)if(S>>i&1&&S>>j&1&&adj(verts[i],verts[j]))independent=false;if(independent)rank=Math.max(rank,pop(S))}
  const uniform=maximumMatchings(2,2,signs)[0]===2&&maximumMatchings(2,2,15^signs)[0]===2;
  if(uniform)result.C4UniformSafe++;if(rank<=2)result.C4FullSafe++;
 }
 if(result.C4UniformSafe!==2||result.C4FullSafe!==0)throw Error("C4 mismatch");
 // Exact deletion cost and every signing of the strict ten-vertex example.
 const n=10,V=(1<<n)-1,X=(1<<1)|(1<<3),K=X|(1<<5)|(1<<8);
 const edges=[[0,1],[0,4],[0,5],[0,9],[1,2],[1,6],[1,8],[2,4],[2,5],[2,9],[3,5],[3,6],[3,8],[4,6],[6,7],[7,9]];
 const A=Array(n).fill(0);for(const [u,v] of edges){if(A[u]&A[v])throw Error("triangle");A[u]|=1<<v;A[v]|=1<<u}
 const rank=(A)=>{let dp=new Uint8Array(1<<A.length);for(let S=1;S<dp.length;S++){let bit=S&-S,v=31-Math.clz32(bit),T=S^bit;dp[S]=Math.max(dp[T],1+dp[T&~A[v]])}return dp};
 const R=rank(A),a=R[V],d=Array(a+1).fill(n);for(let S=0;S<=V;S++)for(let k=0;k<=a-R[S];k++)d[k]=Math.min(d[k],n-pop(S));
 const closed=S=>{let C=S;for(let v=0;v<n;v++)if(S>>v&1)C|=A[v];return C};
 const cross=edges.filter(([u,v])=>((X>>u)&1)!==((X>>v)&1)).map(([u,v])=>X>>u&1?[u,v]:[v,u]);
 let matchings=0;for(let i=0;i<cross.length;i++)for(let j=i+1;j<cross.length;j++){let S=0;for(let u of [...cross[i],...cross[j]])S|=1<<u;let e=edges.filter(([u,v])=>(S>>u&1)&&(S>>v&1)).length;if(pop(S)===4&&e===2)matchings++}
 const verts=[];for(let v=0;v<n;v++){verts.push([v,0]);if(X>>v&1)verts.push([v,1])}
 const hist={};for(let s=0;s<1<<cross.length;s++){
   const c=(x,u)=>{const k=cross.findIndex(([v,w])=>x===v&&u===w);return k<0?-1:(s>>k)&1};
   const adj=([x,i],[y,j])=>X>>x&1?(X>>y&1?i!==j&&!Array.from({length:n},(_,u)=>u).some(u=>c(x,u)===i&&c(y,u)===j):c(x,y)===i):X>>y&1?c(y,x)===j:!!(A[x]>>y&1);
   const B=verts.map(p=>verts.reduce((b,q,j)=>b|(adj(p,q)?1<<j:0),0));
   for(let i=0;i<B.length;i++)for(let j=i+1;j<B.length;j++)if((B[i]>>j&1)&&(B[i]&B[j]))throw Error("augmented triangle");
   const dp=rank(B),v=dp[dp.length-1];hist[v]=(hist[v]||0)+1;
 }
 result.strictExample={a,costs:d,localRank:R[K],closedSize:pop(closed(K)),complementRank:R[V&~closed(K)],crossClosedSizes:cross.map(([u,v])=>pop(closed((1<<u)|(1<<v)))),inducedCrossMatchingsOfTwo:matchings,augmentedRanks:hist};
 if(a!==4||d.join(",")!=="0,3,5,8,10"||pop(closed(K))!==7||R[V&~closed(K)]!==2||matchings!==0||result.strictExample.crossClosedSizes.some(x=>x<d[2])||hist[5]!==78||hist[6]!==50)throw Error("strict example mismatch");
 result.passed=true;result.scope="All labelled bipartite graphs on 1..4 vertices per side; direct enumerated maximum matchings vs all capacity cuts and Hall cuts, every edge signing through 3x3, actual augmented C4 and strict ten-vertex example. Finite audits only.";
 return result;
})();
console.log(JSON.stringify(report,null,2));
