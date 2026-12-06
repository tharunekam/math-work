'use strict';
// Run with node boundary_orientation_transport.js.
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
  let derivatives=0,orthogonal=0,roots=0;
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
    for(let x=0;x<N;x++){
      const mask=cells[at[x]].mask,R=[],M=[];
      for(let i=0;i<n;i++)((mask>>i)&1?R:M).push(i);
      const fixed=(v,k)=>(cells[at[v]].mask>>k)&1;
      const W=(p,b)=>R.reduce((u,i)=>u|(fixed(p^(1<<i),b)<<i),0);
      const ws=M.map(b=>W(x,b));
      const e=ws.reduce((v,u)=>v+pop(u),0);
      check(e<=2*M.length+R.length,'sharp far-square bound');
      for(let h=0;h<R.length;h++)for(let l=h+1;l<R.length;l++){
        const i=R[h],k=R[l],g=p=>fixed(p^(1<<i),k),g0=g(x);
        check(g0+fixed(x^(1<<k),i)===1,'complementary boundary orientation');
        for(const b of M){
          const delta=g0^g(x^(1<<b));
          check(delta===(fixed(x^(1<<i),b)&fixed(x^(1<<k),b)),'derivative is the physical intersection');derivatives++;
        }
        for(let u=0;u<M.length;u++)for(let v=u+1;v<M.length;v++){
          const b=M[u],c=M[v];
          function word(a){
            const y=x^(1<<a);
            return fixed(y,b)+2*fixed(y,c)+4*fixed(y^(1<<c),b)+8*fixed(y^(1<<b),c);
          }
          const a=word(i),d=word(k);
          check(!(pop(a&d)&1),'orthogonal geometric words');orthogonal++;
        }
      }
      const weights=Array.from({length:n},(_,i)=>1+((x+i*3)%5)),max=Math.max(...weights);
      const r0=R.reduce((a,i)=>a+weights[i],0),m0=M.reduce((a,i)=>a+weights[i],0);
      let tw=0;for(let u=0;u<M.length;u++)for(const i of R)if(ws[u]&(1<<i))tw+=weights[M[u]]*weights[i];
      check(tw<=max*(2*m0+r0),'weighted local incidence charge');roots++;
    }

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
  return {partitions,roots,derivatives,orthogonal,testedCuts,retainedThreeAllSix:forbidden,missingThreeAllSix:reversed,maximumRetainedThreeFarEdges:maximumFar};
}

function compatibility(){
  const odd=[7,11,13,14];let patterns=0,accepted=0,overlappingTriples=0;
  for(let o=0;o<16;o++)for(let a=0;a<=7;a++)for(let b=0;b<=7;b++){
    const words=[...Array(a).fill(5),...Array(b).fill(10),...odd.filter((_,k)=>o&(1<<k))];
    patterns++;if(words.some((s,i)=>words.slice(i+1).some(t=>pop(s&t)&1)))continue;
    accepted++;
    const A=words.reduce((v,s,i)=>v|((s&1?1:0)<<i),0),B=words.reduce((v,s,i)=>v|((s&2?1:0)<<i),0);
    const both=pop(A&B);check(both<=2,'common-boundary size');
    if(Math.min(pop(A),pop(B))>=3&&both){
      check(pop(A)===3&&pop(B)===3&&both===2,'only two intersecting triples');overlappingTriples++;
    }
  }
  let families=0,ternaryFamilies=0;
  const cols=Array.from({length:32},(_,k)=>k).filter(k=>pop(k)>=3);
  for(let bits=0;bits<2**cols.length;bits++){
    const set=cols.filter((_,i)=>bits&(1<<i));
    if(set.some((u,i)=>set.slice(i+1).some(v=>(u&v)&&!(pop(u)===3&&pop(v)===3&&pop(u&v)===2))))continue;
    families++;
    const triples=set.filter(s=>pop(s)===3),union=triples.reduce((a,s)=>a|s,0);
    check(triples.length<=pop(union),'independence count');
    function match(q,used){return q===triples.length||Array.from({length:5},(_,k)=>1<<k)
      .some(b=>(b&triples[q])&&!(b&used)&&match(q+1,used|b));}
    check(match(0,0),'distinct representatives');
    if(triples.length)ternaryFamilies++;
  }
  return {patterns,accepted,overlappingTriples,families,ternaryFamilies};
}

function sevenTreeTests(){
  const c2=z=>z<2?0:z*(z-1)/2;
  function embeddings(B){
    const m=B.length,r=B[0].length,degrees=B.map(c=>c.reduce((a,b)=>a+b,0));let total=0n;
    for(let u=0;u<m;u++)for(let v=0;v<m;v++)if(u!==v){
      let common=0;for(let i=0;i<r;i++)common+=B[u][i]*B[v][i];
      for(let t=0;t<=2;t++){
        const cb=t===0?1:t===1?common-1:c2(common-1);
        const ab=2-t===0?1:2-t===1?degrees[u]-common:c2(degrees[u]-common);
        if(common&&cb&&ab)total+=BigInt(common)*BigInt(2*cb*ab)*BigInt(2*c2(degrees[v]-1-t));
      }
    }
    return total;
  }
  let small=0,trees=0;
  for(let h=0;h<1024;h++){
    const B=Array.from({length:2},(_,b)=>Array.from({length:5},(_,i)=>(h>>(5*b+i))&1));
    let exact=0;
    function order(a,left){
      if(left.length){for(const i of left)order(a.concat(i),left.filter(v=>v!==i));return;}
      for(let b=0;b<2;b++)if(B[b][a[0]]&&B[1-b][a[0]]&&B[b][a[1]]&&B[b][a[2]]
        &&B[1-b][a[3]]&&B[1-b][a[4]])exact++;
    }
    order([],[0,1,2,3,4]);check(BigInt(exact)===embeddings(B),'labelled tree embedding formula');
    trees+=exact;small++;
  }
  let seed=1236601,cases=0;
  function next(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;}
  for(const [r,m] of [[112,170],[160,180],[200,220],[271,159]]){
    for(const threshold of [12,15,16]){
      const B=Array.from({length:m},()=>Array.from({length:r},()=>+((next()>>>28)<threshold)));
      const e=B.reduce((a,c)=>a+c.reduce((z,x)=>z+x,0),0);
      const t=embeddings(B),rem=BigInt(Math.max(0,e-40*(m+r)));
      check(t*65536n*BigInt(r)*BigInt(m)**4n>=rem**6n,'finite tree supersaturation');
      cases++;
    }
  }
  return {labelledMatrices:small,enumeratedTreeEmbeddings:trees,denseRectangularMatrices:cases};
}


function integralSlack(){
  let inequalities=0;const laws=[];
  for(const n of [13,14]){
    const root=[];
    for(let r=0;r<=n;r++){
      const m=n-r;
      const h=Math.max(r%4>=2?2:r%4,r>=m+2?2:0);
      const bound=(2*r-n)**2+8*h;
      check(bound>=(n===13?17:16),'integral finite-dimension slack');root.push(bound);inequalities++;
    }
    laws.push({n,minimum:Math.min(...root)});
  }
  return {inequalities,laws};
}

console.log(JSON.stringify({localWords:compatibility(),actualFive:exactFive(),tree:sevenTreeTests(),integral:integralSlack()},null,2));
