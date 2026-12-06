"use strict";

// Counts every geometric square once, and every unordered triple at each root.
function choose2(n) { return n * (n - 1) / 2; }
function choose3(n) { return n * (n - 1) * (n - 2) / 6; }
function assert(ok, msg) { if (!ok) throw Error(msg); }
function geometry(n) {
  const size=2**n,unit=Array.from({length:n},(_,i)=>2**i),pairs=[];
  const pairID=Array.from({length:n},()=>Array(n).fill(-1));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    pairID[i][j]=pairID[j][i]=pairs.length;pairs.push([i,j]);
  }
  return {n,size,unit,pairs,pairID};
}
function edgeIndices(g) {
  let next=0;
  return Array.from({length:g.n},(_,i)=>{
    const row=new Int32Array(g.size);
    for(let x=0;x<g.size;x++)if(!(x & g.unit[i]))row[x]=row[x ^ g.unit[i]]=next++;
    return row;
  });
}
function count(g,flag) {
  const {n,size,unit,pairs,pairID}=g;
  const row=Array(n).fill(0),empty=Array(pairs.length).fill(0);
  const opp=Array(pairs.length).fill(0),gram=Array(pairs.length).fill(0);
  const hole=Array.from({length:pairs.length},()=>new Uint8Array(size));
  let full=0,flip=0,triangle=0,wedge=0;
  for(let i=0;i<n;i++)for(let x=0;x<size;x++)if(!(x & unit[i]))row[i]+=flag(i,x);
  for(let a=0;a<pairs.length;a++){
    const [i,j]=pairs[a],bi=unit[i],bj=unit[j];
    for(let x=0;x<size;x++)if(!(x & (bi|bj))){
      const z=[flag(i,x),flag(i,x^bj),flag(j,x),flag(j,x^bi)];
      const s=z.reduce((a,b)=>a+b,0);
      if(s===4)full++;
      if(s===2 && z[0]===z[1])opp[a]++;
      if(s===0){empty[a]++;for(const y of [x,x^bi,x^bj,x^bi^bj])hole[a][y]=1;}
      gram[a]+=((2*z[0]-1)+(2*z[1]-1))*((2*z[2]-1)+(2*z[3]-1));
    }
  }
  for(let x=0;x<size;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
    const ij=hole[pairID[i][j]],ik=hole[pairID[i][k]],jk=hole[pairID[j][k]];
    const a=ij[x],b=ik[x],c=jk[x];
    flip+=(a^ij[x^unit[k]])+(b^ik[x^unit[j]])+(c^jk[x^unit[i]]);
    triangle+=a*b*c;wedge+=a*b+a*c+b*c;
  }
  return {n,size,row,empty,opp,gram,full,flip,triangle,wedge,hole};
}
let allGraphs=0,freeGraphs=0,priceTests=0,triangleTests=0,exactZeroCases=0,conditionalTests=0;
const sum=a=>a.reduce((z,y)=>z+y,0);
function floatLE(x,y,msg){assert(x<=y+1e-12,msg);}
function audit(g,s) {
  allGraphs++;
  const {n,size,row,empty,opp,gram,full,flip,triangle,wedge}=s;
  const K=size/4,pairCount=choose2(n),v=sum(empty)/(K*pairCount);
  const d=sum(empty.map(q=>Math.min(q,K-q)))/(K*pairCount);
  if(n>=3){
    const denominator=3*size*choose3(n);
    assert(wedge-3*triangle<=flip/2,"oriented wedge loss");
    floatLE(((n-1)*v*v-v)/(n-2)-flip/denominator,3*triangle/denominator,"triangle lower bound");
    triangleTests++;
    if(flip===0){
      for(let a=0;a<g.pairs.length;a++){
        const [i,j]=g.pairs[a],q=empty[a];
        assert(q===0||q===K,"constant pair");
        assert((q===K)===(row[i]===0&&row[j]===0),"clique of absent rows");
      }
      exactZeroCases++;
    }
  }
  if(full)return;
  freeGraphs++;
  const b=row.map(r=>r-K),p=sum(row)/(2*K*n);
  let distortion=0;
  for(let a=0;a<g.pairs.length;a++){
    const [i,j]=g.pairs[a],q=empty[a],D=Math.min(q,K-q);
    assert(gram[a]===4*(q-opp[a]),"signed corner Gram identity");
    assert(2*q<=Math.max(0,-b[i])+Math.max(0,-b[j])+2*D,"pairwise negative-bias price");
    if(b[i]>0&&b[j]>0)assert(q===D,"positive rows");
    distortion+=D;
  }
  assert(sum(b.map(x=>Math.max(0,x)))**2<=n*K*K+2*K*distortion,"positive signed budget");
  assert(sum(b)**2<=n*K*K+2*K*sum(empty),"lower vacancy budget");
  floatLE(2*p+v,1+Math.sqrt(1/n+(1-1/n)*d)+d,"finite-price bound");priceTests++;
  if(n>=3){
    const gamma=flip/(3*size*choose3(n));floatLE(d,(n-2)*gamma/2,"random-coordinate influence");
    floatLE(2*p+v,1+Math.sqrt(1/n+(1-1/n)*(n-2)*gamma/2)+(n-2)*gamma/2,"influence price");
  }
}
function restrictions(g,flag,s){
  if(s.full)return;
  const n=g.n, gamma=s.flip/(3*g.size*choose3(n));
  for(let m=2;m<n;m++){
    const h=geometry(m),local=2**m;
    let countFaces=0,totalD=0,totV=0,totP=0;
    for(let mask=1;mask<g.size;mask++){
      const axes=g.unit.filter(b=>mask&b);if(axes.length!==m)continue;
      const chart=Array.from({length:local},(_,x)=>axes.reduce((y,bit,j)=>y+((x>>j & 1)*bit),0));
      for(let base=0;base<g.size;base++)if(!(base&mask)){
        const z=count(h,(a,y)=>flag(Math.log2(axes[a]),base|chart[y]));
        totalD+=sum(z.empty.map(q=>Math.min(q,local/4-q)))/(choose2(m)*local/4);
        totV+=sum(z.empty)/(choose2(m)*local/4);totP+=sum(z.row)/(m*local/2);
        countFaces++;
      }
    }
    floatLE(totalD/countFaces,(m-2)*gamma/2,"averaged actual subface transfer");
    floatLE(Math.abs(totV/countFaces-sum(s.empty)/(choose2(n)*g.size/4)),0,"vacancy restriction");
    floatLE(Math.abs(totP/countFaces-sum(s.row)/(n*g.size/2)),0,"edge restriction");
    conditionalTests++;
  }
}

// Integer arithmetic for the signed-mark coupling and the cubic loss.
const cubicChecks={laws:0,positivePrice:0,nonzeroDegreeChanges:0,clippedComparisons:0,flagChangesCompared:0,maximumRatioNumerator:0,maximumRatioDenominator:1,ratioFour:0};
function cubic(g,s,flag,weights){
  if(s.full)return;
  const {n,size,unit,pairs}=g,W=sum(weights),J=sum(weights.map(w=>w*w)),B=size*W*W;
  const counts=Array.from({length:size},()=>Array(n).fill(0));
  for(let x=0;x<size;x++)for(let a=0;a<pairs.length;a++)if(s.hole[a][x]){
    const [i,j]=pairs[a];counts[x][i]+=weights[j];counts[x][j]+=weights[i];
  }
  let v=0,e=0,rho=0,absolute=0;
  for(let x=0;x<size;x++)for(let i=0;i<n;i++){
    const wi=weights[i],z=counts[x][i];v+=wi*z;e+=wi*W*flag(i,x);
    for(let k=0;k<n;k++){
      rho+=wi*weights[k]*Math.abs(z-counts[x^unit[k]][i]);
      for(let j=0;j<n;j++)if(j!==i)absolute+=wi*weights[k]*weights[j]*Math.abs(
        s.hole[g.pairID[i][j]][x]-s.hole[g.pairID[i][j]][x^unit[k]]);
    }
  }
  assert(rho<=absolute,"coherent degree variation is bounded by individual flag changes");
  assert(absolute<=4*rho,"full vacancy influence is at most four times the averaged degree variation");
  cubicChecks.flagChangesCompared++;if(absolute&&absolute===4*rho)cubicChecks.ratioFour++;
  if(absolute*cubicChecks.maximumRatioDenominator>rho*cubicChecks.maximumRatioNumerator){
    let a=absolute,b=rho;while(b){const z=a%b;a=b;b=z;}cubicChecks.maximumRatioNumerator=absolute/a;cubicChecks.maximumRatioDenominator=rho/a;
  }
  cubicChecks.laws++;if(rho)cubicChecks.nonzeroDegreeChanges++;
  const E=2*e+v-B;
  if(E<=0)return;
  const Z=BigInt,C=Z(B),H=Z(E),w=Z(W),a=Z(J),q=Z(rho);
  assert(q*(C+2n*H)*C*w*w>=2n*H*(H*H*w*w-a*C*C)*w,"exact positive cubic obstruction");
  // t=2E/(B+2E). h_i below is the numerator with common denominator W*2E.
  const td=2*E*W;
  let slack=0,markVac=0n,markVar=0;
  for(let x=0;x<size;x++)for(let i=0;i<n;i++){
    const wi=weights[i],yi=counts[x][i],hi=Math.max(0,td-(B+2*E)*yi);
    assert(!flag(i,x)||hi===td,"a retained edge has zero vacancy degree");
    slack+=wi*(td-(2*E)*yi-hi);
    for(let j=0;j<n;j++){
      const wj=weights[j],hj=Math.max(0,td-(B+2*E)*counts[x][j]);
      if(i!==j&&s.hole[g.pairID[i][j]][x])markVac+=Z(wi*wj)*Z(hi)*Z(hj);
      const shifted=Math.max(0,td-(B+2*E)*counts[x^unit[j]][i]);
      markVar+=wi*wj*Math.abs(hi-shifted);
    }
  }
  const S=Z(size),T=Z(td),D=Z(slack);
  const M=(H*w*S*T+C*D); // numerator of epsilon+Delta, denominator B*W*size*td
  const gramRHS=a*S*T*T+Z(markVac)+Z(markVar)*T;
  assert(M*M<=gramRHS*C*C*S,"weighted marked signed Gram bound");
  assert(Z(markVac)*C<=2n*H*D*w*T,"small-marked-vacancy charge");
  cubicChecks.positivePrice++;cubicChecks.clippedComparisons+=2;
}

for(let n=2;n<=3;n++){
  const g=geometry(n),indices=edgeIndices(g);
  for(let mask=0;mask<2**(n*2**(n-1));mask++){
    const flag=(i,x)=>(mask>>>indices[i][x])&1;
    const z=count(g,flag);audit(g,z);
    if(n===3)restrictions(g,flag,z);
    if(n===3)for(const weights of [[1,1,1],[1,2,3]])cubic(g,z,flag,weights);
  }
}
let random=298344565;
function rand(){random=(Math.imul(random,1664525)+1013904223)>>>0;return random;}
{
  const g=geometry(4),indices=edgeIndices(g);
  for(let t=0;t<2048;t++){
    const u=rand(),mask=t%3===0?u:(u&rand());
    const flag=(i,x)=>(mask>>>indices[i][x])&1,z=count(g,flag);audit(g,z);
    if(t<512){restrictions(g,flag,z);cubic(g,z,flag,[1,1,2,3]);}
  }
}
function parity(x){let p=0;while(x){x&=x-1;p^=1;}return p;}
const constructions=[];
for(const [n,k,cut] of [[7,1,[0,3]],[9,2,[0,1,4,7]],[11,2,[0,0,9,9]],[11,2,[1,3,4,8]],[12,1,[4,4]]]){
  const g=geometry(n),prefix=2**k-1;
  const flag=(i,x)=>i>=k&&i<k+cut[x&prefix]?0:parity(x&~g.unit[i]);
  const z=count(g,flag);audit(g,z);
  assert(z.full===0,"square-free selector example");
  const p=sum(z.row)/(n*g.size/2),v=sum(z.empty)/(choose2(n)*g.size/4);
  floatLE(Math.abs(2*p-(1-sum(cut)/(cut.length*n))),0,"selector edge count");
  floatLE(Math.abs(v-sum(cut.map(choose2))/(cut.length*choose2(n))),0,"selector vacancy count");
  const onlyBulkDenominator=3*g.size*choose3(n);
  floatLE(z.flip/onlyBulkDenominator,k/n,"selector influence cap");
  constructions.push({n,selectors:k,inactiveCounts:cut,edges:sum(z.row),emptySquares:sum(z.empty),changedFlags:z.flip});
}
const pairedSeeds=[];
for(const t of [2,3]){
  const g=geometry(4*t),n=g.n;
  const flag=(i,x)=>{
    let F=0,r=0;const bits=[];
    for(let a=0;a<t;a++){const y=(x>>(2*a+1))&1,b=((x>>(2*a))&1)^y;F^=y^(b&r);r^=b;bits.push(b);}
    return i<2*t?r^bits[i>>1]^(i&1): F^parity((x&~g.unit[i])>>(2*t));
  };
  const z=count(g,flag);audit(g,z);
  assert(z.full===0&&z.row.every(c=>c===g.size/4),"paired balanced cube");
  assert(8*2*sum(z.empty)===n*n*g.size/4,"paired vacancy 1/8 with iid axes");
  let yFlips=0;
  for(let x=0;x<g.size;x++)for(let i=2*t;i<n;i++){
    const Y=z.hole.reduce((tot,h,a)=>tot+(g.pairs[a].includes(i)?h[x]:0),0);
    assert(Y===(1-flag(i,x))*t,"paired seed aggregate vacancies");
    for(let k=2*t;k<n;k++)if(i!==k)yFlips+=Math.abs(Y-(1-flag(i,x^g.unit[k]))*t);
  }
  assert(yFlips===g.size*(2*t)*(2*t-1)*t,"paired nonzero transverse changes");pairedSeeds.push({n,emptySquares:sum(z.empty),yFlips});
}
console.log(JSON.stringify({cubicChecks,pairedSeeds,allGraphs,freeGraphs,priceTests,triangleTests,exactZeroCases,conditionalTests,constructions},null,2));
