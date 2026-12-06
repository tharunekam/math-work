'use strict';
// Run with node far_corner_bicliques.js.
function check(value, message) { if (!value) throw Error(message); }
function pop(value) {
  let result=0;
  while (value) { value &= value-1; result++; }
  return result;
}
function exactFive() {
  const n=5, N=1<<n, cells=[], coveredBy=Array.from({length:N},()=>[]);
  for(let mask=0;mask<N;mask++) for(let value=0;value<N;value++) {
    if(value & ~mask) continue;
    const sites=[];
    for(let x=0;x<N;x++) if((x&mask)===value) sites.push(x);
    const index=cells.length;
    cells.push({mask,value,sites});
    for(const x of sites) coveredBy[x].push(index);
  }
  const conflicts=cells.map(a=>cells.map((b,index)=>{
    const d=pop(a.mask & b.mask & (a.value^b.value));
    return d===0 || d===2 ? index : -1;
  }).filter(i=>i>=0));
  const blocked=new Uint16Array(cells.length), at=new Int16Array(N).fill(-1);
  let partitions=0, testedCuts=0, forbidden=0, reversed=0, maximumFar=-1;
  function visit() {
    let options=null;
    for(let x=0;x<N;x++) if(at[x]<0) {
      const available=coveredBy[x].filter(i=>!blocked[i]);
      if(!available.length)return;
      if(options===null || available.length<options.length)options=available;
    }
    if(options!==null) {
      for(const i of options){
        for(const k of conflicts[i])blocked[k]++;
        for(const x of cells[i].sites)at[x]=i;
        visit();
        for(const x of cells[i].sites)at[x]=-1;
        for(const k of conflicts[i])blocked[k]--;
      }
      return;
    }
    partitions++;
    // Full labelled enumeration makes root 0 representative of every root.
    for(let mask=0;mask<N;mask++) if(pop(mask)===3) {
      testedCuts++;
      let allFar=0, retainedFirst=true, missingFirst=true;
      for(let i=0;i<n;i++){
        const inFirst=(mask>>i)&1, retained=Number(at[0]!==at[1<<i]);
        retainedFirst=retainedFirst && retained===inFirst;
        missingFirst=missingFirst && retained!==inFirst;
        if(!inFirst)continue;
        for(let j=0;j<n;j++)if(!(mask&(1<<j))){
          const a=1<<i,b=1<<j,f=at[a|b];
          if(f!==at[a]&&f!==at[b])allFar++;
        }
      }
      if(retainedFirst)maximumFar=Math.max(maximumFar,allFar);
      if(allFar===6) {
        forbidden+=Number(retainedFirst);
        reversed+=Number(missingFirst);
      }
    }
  }
  visit();check(!forbidden && reversed>0,'oriented obstruction or reverse witness');
  return {partitions,testedCuts,retainedThreeAllSix:forbidden,missingThreeAllSix:reversed,maximumRetainedThreeFarEdges:maximumFar};
}
function direct(n, flag) {
  const N=1<<n, singleAndAdjacent=[0,0];
  let sumE=0,sumD=0,sumChoose=0,hom=0,distinct=0,localTests=0;
  for(let x=0;x<N;x++){
    const R=[],M=[];
    for(let i=0;i<n;i++) (flag(x,i)?R:M).push(i);
    sumD+=R.length;sumChoose+=R.length*(R.length-1)/2;
    const link=Array.from({length:n},()=>new Uint8Array(n));
    let e=0, atRoot=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++) {
      const f=flag(x,i),g=flag(x,j),u=flag(x^(1<<j),i),v=flag(x^(1<<i),j);
      const size=f+g+u+v;
      check(size<4,'full input square');
      if(!(x&(1<<i))&&!(x&(1<<j))){
        singleAndAdjacent[0]+=Number(size===1);
        singleAndAdjacent[1]+=Number(size===2 && f!==u && g!==v);
      }
      if(u&&v&&f!==g){if(f)link[i][j]=1;else link[j][i]=1;e++;}
    }
    for(const b of M)for(const c of M){
      let common=0;for(const i of R)common+=link[i][b]*link[i][c];
      atRoot+=common**3;
      if(b!==c)distinct+=common*(common-1)*(common-2);
    }
    check(BigInt(atRoot)*BigInt(R.length)**3n*BigInt(M.length)**4n>=BigInt(e)**6n,'bipartite moment');
    sumE+=e;hom+=atRoot;localTests++;
  }
  check(sumE===sumChoose-singleAndAdjacent[1],'exact far-pair charge');
  check(BigInt(hom)*BigInt(sumD)**3n*BigInt(N*n-sumD)**4n>=BigInt(N)**2n*BigInt(sumE)**6n,'global Holder');
  if(n>=5){
    const offending=singleAndAdjacent[0]+singleAndAdjacent[1], totalFaces=n*(n-1)*N/8;
    check(BigInt(distinct)*BigInt(totalFaces)<=8n*BigInt(offending)*BigInt(N*n**5),'five-face union');
  }
  return {hom,distinct,localTests};
}
function cubeTests() {
  let squareFreeThree=0,roots=0,hom=0,distinct=0,sampled=0;
  const n=3,N=8,idx=Array.from({length:3},()=>Array(8));let e=0;
  for(let i=0;i<3;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))idx[i][x]=idx[i][x|(1<<i)]=e++;
  for(let mask=0;mask<4096;mask++){
    const f=(x,i)=>(mask>>idx[i][x])&1;let valid=true;
    for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(f(x,i)&&f(x,j)&&f(x^(1<<i),j)&&f(x^(1<<j),i))valid=false;
    if(!valid)continue;
    const r=direct(3,f);squareFreeThree++;roots+=r.localTests;hom+=r.hom;
  }
  let state=0x961bd21f;
  function next(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0;}
  for(let n=5;n<=7;n++)for(let trial=0;trial<160;trial++){
    // Greedily insert edges in a shuffled order; random initial truncation
    // samples sparse and maximal square-free hosts without rejection bias
    // affecting any claimed deterministic inequalities.
    const N=1<<n, f=Array.from({length:n},()=>new Uint8Array(N)), order=[];
    for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))order.push([x,i]);
    for(let k=order.length-1;k>0;k--){const j=next()%(k+1);[order[j],order[k]]=[order[k],order[j]];}
    const bound=trial%3===0?Math.floor(order.length*(next()/0x100000000)):order.length;
    for(let k=0;k<bound;k++){
      const [x,i]=order[k], y=x^(1<<i);let ok=true;
      for(let j=0;j<n;j++)if(j!==i && f[j][x]&&f[j][y]&&f[i][x^(1<<j)])ok=false;
      if(ok)f[i][x]=f[i][y]=1;
    }
    const a=direct(n,(x,i)=>f[i][x]);sampled++;roots+=a.localTests;hom+=a.hom;distinct+=a.distinct;
  }
  return {squareFreeThree,sampled,roots,hom,distinct};
}
console.log(JSON.stringify({Q5:exactFive(),actualGraphTests:cubeTests()},null,2));
