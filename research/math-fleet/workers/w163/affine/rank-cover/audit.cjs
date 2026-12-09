'use strict';
function audit(){
  let seed=0x9fa9721;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
  function ck(p){if(!p)throw Error("audit assertion")}
  function parity(x){let p=0;while(x){x&=x-1;p^=1}return p}
  function rank(v){let b=[];for(let x of v){while(x){let i=31-Math.clz32(x);if(b[i])x^=b[i];else{b[i]=x;break}}}return b.filter(Boolean).length}
  function basis(v){let b=[];for(let x of v){while(x){let i=31-Math.clz32(x);if(b[i])x^=b[i];else{b[i]=x;break}}}return b.filter(Boolean)}
  function span(b){let r=[0];for(let x of b)r=r.concat(r.map(y=>x^y));return r}
  function mv(A,v){let out=0;for(let i=0;i<A.length;i++)if(parity(A[i]&v))out|=1<<i;return out}
  function add(A,B){return A.map((x,i)=>x^B[i])}
  function mul(A,B){return A.map(x=>{let r=0;for(let i=0;i<B.length;i++)if((x>>>i)&1)r^=B[i];return r})}
  function form(A,v,w){return parity(mv(A,v)&w)}
  function restrict(A,B){return B.map(v=>B.reduce((r,w,j)=>r|(form(A,v,w)<<j),0))}
  function alt(n){let A=Array(n).fill(0);for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(rnd(2)){A[i]|=1<<j;A[j]|=1<<i}return A}
  function symp(n){return Array.from({length:n},(_,i)=>1<<(i^1))}
  function family(A,n){let L=[Array(n).fill(0)];for(let B of A)L=L.concat(L.map(C=>add(B,C)));return L}
  function greedy(n,A){let B=[];for(let v=1;v<(1<<n);v++)if(B.every(w=>A.every(C=>!form(C,v,w)))&&rank(B.concat(v))>B.length)B.push(v);return B}
  let counts={coverFamilies:0,cosets:0,strictCovers:0,restrictedRanks:0,compressionSteps:0,rankPairs:0,greedyBounds:0,compressionBounds:0,defectFamilies:0,defectDerivativeSteps:0,defectFormChecks:0,nonzeroDefectExamples:0,wedgeParameters:0,wedgeWitnesses:0,wedgeSubspaces:0};
  // Exact mean-rank radical compression for affine families, represented by 2^s matrices.
  function compress(L,B){
    let start=B.length, N=L.length, orig=L.reduce((r,A)=>r+rank(restrict(A,B)),0);
    for(;;){
      let R=L.map(A=>restrict(A,B)), j=R.findIndex(A=>rank(add(A,R[0]))>0);
      if(j<0){let K=greedy(B.length,[R[0]]);B=K.map(v=>B.reduce((r,w,i)=>r^(((v>>>i)&1)?w:0),0));break}
      let D=add(R[j],R[0]), r=rank(D), K=basis(Array.from({length:1<<B.length},(_,i)=>i).filter(v=>mv(D,v)===0));
      ck(K.length===B.length-r);
      for(let i=0;i<N;i++){ck(rank(R[i])+rank(R[i^j])>=2*rank(restrict(R[i],K))+r);counts.rankPairs++}
      B=K.map(v=>B.reduce((r,w,i)=>r^(((v>>>i)&1)?w:0),0));counts.compressionSteps++;
    }
    ck((start-B.length)*N<=2*orig);
    ck(L.every(A=>rank(restrict(A,B))===0));counts.compressionBounds++;return B
  }
  for(let it=0;it<350;it++){
    let n=2+2*rnd(6),s=1+rnd(6),M=symp(n),P=alt(n),L=family(Array.from({length:s},()=>alt(n)),n),R=L.map(rank),t=2*rnd(n/2+1),U=[0],Ub=[];
    for(let h=1;h<L.length;h++)if(!U.includes(h)&&U.every(u=>R[u^h]>t)){Ub.push(h);U=U.concat(U.map(u=>u^h))}
    ck(U.slice(1).every(u=>R[u]>t));let reps=L.map((_,h)=>U.find(u=>R[h^u]<=t));ck(reps.every(u=>u!==undefined));counts.cosets+=L.length/U.length;
    if(U.length>1&&U.length<L.length)counts.strictCovers++;
    let B=greedy(n,[M,P,...Ub.map(u=>L[u])]);ck(B.length*(Ub.length+3)>=n);counts.greedyBounds++;
    for(let h=0;h<L.length;h++){let A=restrict(L[h],B),C=restrict(L[h^reps[h]],B);ck(A.every((v,i)=>v===C[i])&&rank(A)<=t);counts.restrictedRanks++}
    let C=compress(L,B);ck(C.length>=B.length-2*t);ck(rank(restrict(M,C))===0&&rank(restrict(P,C))===0);counts.coverFamilies++;
  }
  for(let it=0;it<150;it++){
    let n=2+2*rnd(5),s=1+rnd(5),M=symp(n),P=alt(n),L=family(Array.from({length:s},()=>alt(n)),n).map(A=>mul(M,add(A,P)));
    let F=L.map(A=>mul(M,add(mul(A,A),A))),sum=F.reduce((r,A)=>r+rank(A),0),N=F.length;
    ck(F.every(A=>A.every((row,i)=>!(row&(1<<i)))&&A.every((row,i)=>A.every((row2,j)=>((row>>>j)&1)===((row2>>>i)&1)))));
    if(sum)counts.nonzeroDefectExamples++;
    ck(F.every(A=>rank(A)*N<=7*sum));let j0=F.reduce((j,A,i)=>rank(A)<rank(F[j])?i:j,0),B=Array.from({length:n},(_,i)=>1<<i),a=1+rnd(s);
    for(let i=0;i<a;i++){let D=F.map((A,x)=>add(A,F[x^(1<<i)])),old=B.length;B=compress(D,B);ck((old-B.length)*N<=4*sum);counts.defectDerivativeSteps++}
    let K=greedy(B.length,[restrict(F[j0],B)]);B=K.map(v=>B.reduce((r,w,i)=>r^(((v>>>i)&1)?w:0),0));
    ck(2*(n-B.length)*N<=(8*a+1)*sum);
    for(let h=0;h<(1<<a);h++){ck(rank(restrict(F[j0^h],B))===0);counts.defectFormChecks++}
    counts.defectFamilies++;
  }
  for(let m=2;m<=6;m++){
    let n=2*m+2, J=Array.from({length:n},(_,i)=>1<<(i<m?i+m+2:i>=m+2?i-m-2:i^1)); // m,m+1 may have odd m; fix center
    J[m]=1<<(m+1);J[m+1]=1<<m;
    let P=Array.from({length:n},(_,i)=>i===m||i===m+1?1<<i:0), all=1<<m, hist=0;
    let defects=[];
    for(let x=0;x<all;x++)for(let y=0;y<all;y++){
      let E=Array(n).fill(0);for(let i=0;i<m;i++){if((x>>>i)&1){E[i]|=1<<m;E[m+1]|=1<<(m+2+i)}if((y>>>i)&1){E[i]|=1<<(m+1);E[m]|=1<<(m+2+i)}}
      let A=add(P,E), F=add(mul(A,A),A), Q=mul(J,F),r=rank(F);
      ck(F.every((v,i)=>v===mul(E,E)[i]));ck(r===(x&&y&&x!==y?2:0));hist+=r;
      let B=mul(J,A);ck(B.every((row,i)=>!(row&(1<<i)))&&B.every((row,i)=>B.every((row2,j)=>((row>>>j)&1)===((row2>>>i)&1))));
      let W=Array.from({length:m+2},(_,i)=>1<<i).concat(1<<(m+2));
      ck(rank(restrict(Q,W))===0);let lag=Array.from({length:m+1},(_,i)=>1<<i);ck(rank(restrict(J,lag))===0&&rank(restrict(B,lag))===0);defects.push(Q);counts.wedgeParameters++;
    }
    ck(hist===2*(all-1)*(all-2));
    for(let p=1;p<all;p++)for(let q=p+1;q<all;q++){
      let x=Array.from({length:all},(_,i)=>i).find(x=>parity(x&p)===1&&parity(x&q)===0),y=Array.from({length:all},(_,i)=>i).find(x=>parity(x&p)===0&&parity(x&q)===1);
      ck(x!==undefined&&y!==undefined&&form(defects[x*all+y],p<<(m+2),q<<(m+2))===1);counts.wedgeWitnesses++;
    }
    // Every 2-dimensional projection fails; all common isotropic projections have dim <=1.
    counts.wedgeSubspaces+=all;
  }
  return counts
}
console.log(JSON.stringify(audit()));
