'use strict';
function verify(){
  let seed=174138,c={rows:0,prefixes:0,ordinaryPairSupports:0,sixDistinctEqualities:0,singletonPairs:0,highPairs:0,selectedBlocks:0,pairedSupports:0,mixedIncidences:0,fiveSiteEqualities:0,retentionChecks:0,nontrivialThinnings:0,zeroSixWithHighPairs:0,arbitraryMatchingChecks:0};
  const rand=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%m;};
  const ok=(v,msg)=>{if(!v)throw Error(msg);};
  const choose2=n=>n*(n-1)/2;
  const pop=m=>{let n=0;while(m){m&=m-1;n++;}return n;};
  function enumerate(A){
    const n=A.length, pairs=new Map(), triples=new Map(), reps=new Map(), E=[],seen=new Set(),deg=Array.from({length:n},()=>Array(n).fill(0)),ap=[];
    const add=(m,k,v)=>{let l=m.get(k);if(!l)m.set(k,l=[]);l.push(v);};
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      let p=(1<<i)|(1<<j);add(pairs,A[i]+A[j],{i,j,p});
      for(let k=j+1;k<n;k++)add(triples,A[i]+A[j]+A[k],p|(1<<k));
    }
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j)add(reps,2*A[i]+A[j],(1<<i)|(1<<j));
    for(let list of pairs.values())for(let i=0;i<list.length;i++)for(let j=i+1;j<list.length;j++){
      const p=list[i],q=list[j];ok(!(p.p&q.p),"pair cancellation");
      const mask=p.p|q.p, ix=[p.i,p.j,q.i,q.j].sort((a,b)=>a-b);ok(!seen.has(mask),"unique four support");seen.add(mask);E.push({mask,ix});
      for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)deg[ix[a]][ix[b]]++;
    }
    const by=Array.from({length:n},()=>[]);
    for(let e of E)for(let i of e.ix)by[i].push(e);
    let B=0,C6=0,C5=0;
    for(let L of by)for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++)if(pop(L[i].mask&L[j].mask)===1)B++;
    for(let [s,L] of triples){
      for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++)if(!(L[i]&L[j]))C6++;
      for(let p of reps.get(s)||[])for(let q of L)if(!(p&q))C5++;
    }
    for(let x=0;x<n;x++)for(let {i,j,p} of pairs.get(2*A[x])||[])if(i!==x&&j!==x)ap.push(p|(1<<x));
    ok(B<=9*C6,"bad pairs bound");
    c.ordinaryPairSupports+=E.length;c.sixDistinctEqualities+=C6;c.singletonPairs+=B;c.fiveSiteEqualities+=C5;
    return {E,deg,B,C6,C5,ap};
  }
  function matchingLabels(A,M,C5){
    const sums=new Map(),gaps=new Map();
    for(let [i,j] of M){let s=A[i]+A[j],d=Math.abs(A[i]-A[j]);sums.set(s,(sums.get(s)||0)+1);gaps.set(d,(gaps.get(d)||0)+1);}
    let lab=0,mix=0;
    for(let k of sums.values())lab+=choose2(k);
    for(let k of gaps.values())lab+=choose2(k);
    for(let [i,j] of M)mix+=(sums.get(A[i]+A[j])-1)*(gaps.get(Math.abs(A[i]-A[j]))-1);
    ok(mix<=3*C5,"mixed class cost");c.mixedIncidences+=mix;return lab;
  }
  function row(A){
    A=[...new Set(A)].sort((a,b)=>a-b);ok(A.length<=30,"mask length");c.rows++;
    const M=[],mate=Array(A.length).fill(-1),data=[];
    for(let n=1;n<=A.length;n++){
      const P=A.slice(0,n),z=enumerate(P),{E,deg,B,C6,C5}=z;
      let H=0;
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(deg[i][j]>=10){
        H++;if(mate[i]<0&&mate[j]<0){mate[i]=j;mate[j]=i;M.push([i,j]);c.selectedBlocks++;}
      }
      c.highPairs+=H;
      if(C6===0&&H>0){c.zeroSixWithHighPairs++;ok(H===M.length,"zero-six high pairs form matching");}
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(deg[i][j]>=10)ok(mate[i]>=0||mate[j]>=0,"maximal online matching");
      let split=0,paired=0,nonsplitUnmatched=0;
      for(let e of E){
        const k=e.ix.filter(i=>mate[i]>=0).length;
        if(e.ix.some(i=>mate[i]>=0&&!(e.mask&(1<<mate[i]))))split++;
        else if(k===4)paired++;
        else nonsplitUnmatched++;
      }
      ok(split<=2*B,"split bound");ok(nonsplitUnmatched<=27*n+B,"residual structural bound");
      ok(paired===matchingLabels(P,M,C5),"exact pair labels");
      ok(E.length-paired<=27*n+27*C6,"total stability");
      c.pairedSupports+=paired;c.prefixes++;
      if(n===A.length){
        for(let it=0;it<5;it++){
          let v=Array.from({length:n},(_,i)=>i);
          for(let i=n-1;i>0;i--){let j=rand(i+1);[v[i],v[j]]=[v[j],v[i]];}
          let Q=[];for(let i=0;i+1<n;i+=2)Q.push([v[i],v[i+1]]);
          matchingLabels(P,Q,C5);c.arbitraryMatchingChecks++;
        }
      }
      data.push(z);
    }
    let keep=0;
    for(let i=0;i<A.length;i++)if(mate[i]<0||i<mate[i])keep|=1<<i;
    for(let n=1;n<=A.length;n++){
      const {E,B,C6,ap}=data[n-1],k=pop(keep&((1<<n)-1));
      ok(2*k>=n,"permanent prefix quota");
      const p4=E.filter(e=>(e.mask&keep)===e.mask).length,p3=ap.filter(m=>(m&keep)===m).length;
      ok(4*p4<=27*n+9*B,"thinned four bound");ok(p3<=k+p4,"midpoint bound");ok(p3+p4+C6<=15*n+42*C6,"combined cost");
      c.retentionChecks++;if(p4<E.length)c.nontrivialThinnings++;
    }
  }
  for(let m=1;m<4096;m++){let A=[];for(let i=0;i<12;i++)if(m&(1<<i))A.push(i);row(A);}
  for(let it=0;it<150;it++){let A=[];const n=8+rand(15);while(A.length<n){let v=rand(50+rand(200));if(!A.includes(v))A.push(v);}row(A);}
  for(let n=13;n<=28;n++)row(Array.from({length:n},(_,i)=>i));
  for(let n=12;n<=15;n++){
    let P=Array.from({length:n},(_,i)=>4**i);row(P.flatMap(x=>[4*x,4*x+1]));
    row(P.flatMap(x=>[4**n-x,4**n+x]));
  }
  row([0,1,4,5,10,15]);
  return c;
}
console.log(JSON.stringify(verify(),null,2));
