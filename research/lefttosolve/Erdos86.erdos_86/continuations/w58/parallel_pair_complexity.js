"use strict";

function pop(x) {
  let count=0;
  for(;x;x&=x-1)count++;
  return count;
}
function check(ok,message){if(!ok)throw Error(message);}
function span(generators) {
  let group=[0];
  for(const v of generators)if(!group.includes(v)){
    group=group.concat(group.map(x=>x^v));
  }
  return group;
}
function cosetMask(group,x){
  let mask=0;
  for(const u of group)mask|=1<<(x^u);
  return mask;
}
function faces(n) {
  const rows=1<<(n-1),v=(i,j)=>((1<<i)^(1<<j))>>1;
  const tables=1<<rows,dir=[0,1];
  const flags=dir.map(i=>Array.from({length:tables},(_,f)=>Array.from({length:n},(_,j)=>{
    let flag=0;for(let x=0;x<rows;x++)if(((f>>x)&1)&&((f>>(x^v(i,j)))&1))flag|=1<<x;
    return flag;
  })));
  let pairBounds=0,assignments=0,projections=0,zeroDefects=0;
  const best={num:0,den:1,witness:null};
  for(let subset=0;subset<(1<<(n-2));subset++){
    const ks=Array.from({length:n-2},(_,a)=>a+2).filter(k=>(subset>>(k-2))&1);
    const Q=span([v(0,1),...ks.map(k=>v(0,k))]),b=Q.length;
    const cosets=[...new Set(Array.from({length:rows},(_,x)=>cosetMask(Q,x)))];
    const charts=[];
    for(let partition=0;partition<(1<<ks.length);partition++){
      const U=span([v(0,1),...ks.filter((_,a)=>(partition>>a)&1).map(k=>v(0,k))]);
      const V=span([v(0,1),...ks.filter((_,a)=>!((partition>>a)&1)).map(k=>v(1,k))]);
      check(new Set(U.flatMap(u=>V.map(w=>u^w))).size===b,"tree generators span the face");
      const sums=group=>Array.from({length:tables},(_,f)=>Array.from({length:rows},(_,x)=>pop(f&cosetMask(group,x))));
      charts.push({left:sums(U),right:sums(V),size:U.length*V.length});
    }
    const getSums=(flag,i)=>flag.map((arr,f)=>cosets.map(c=>[Math.max(0,2*pop(f&c)-b),pop(arr[1-i]&c)]));
    const sums=flags.map(getSums);
    for(let f=0;f<tables;f++)for(let g=0;g<tables;g++){
      const F=flags[0][f],G=flags[1][g],u=F[1],w=G[0];
      const full=pop(u&w);
      const dataI=sums[0][f],dataJ=sums[1][g];
      let penalty=0,conditional=0,surplus=0;
      for(let c=0;c<cosets.length;c++){
        surplus+=dataI[c][0]*dataJ[c][0];conditional+=dataI[c][1]*dataJ[c][1];
      }
      for(const k of ks)penalty+=Math.min(pop(u^F[k]),pop(w^G[k]));
      check(2*Math.abs(conditional-b*full)<=b*penalty,"two-sided product projection bound");
      check(2*surplus<=b*(2*full+penalty),"directional surplus bound");
      pairBounds++;
      if(full===0)zeroDefects++;
      if(penalty>0 && (surplus-b*full)*best.den>best.num*b*penalty){
        best.num=surplus-b*full;best.den=b*penalty;best.witness={n,subset,f,g,full};
      }
      for(const c of charts) {
        let total=0;
        for(let x=0;x<rows;x++)total+=c.left[u][x]*c.right[w][x];
        check(b*total===c.size*conditional,"conditional subgroup independence, all partitions");
        projections++;
      }
      assignments++;
    }
  }
  return {n,assignments,pairBounds,projections,zeroDefects,best};
}

function tripleBudget() {
  const n=3,N=4,even=[0,3,5,6];
  let graphs=0,positiveRight=0,tightPositive=0;
  for(let mask=0;mask<4096;mask++){
    const f=Array.from({length:n},(_,i)=>even.reduce((t,x,bit)=>{
      const slot=(x&((1<<i)-1))+((x>>>(i+1))<<i);
      return t+(((mask>>(i*4+slot))&1)<<bit);
    },0));
    const flag=f.map((F,i)=>f.map((_,j)=>{
      const v=((1<<i)^(1<<j))>>1;
      let t=0;for(let x=0;x<N;x++)t+=(((F>>x)&(F>>(x^v))&1)<<x);return t;
    }));
    const U=f.reduce((a,F)=>a+Math.max(0,2*pop(F)-N),0);
    let PF=0,jumps=0;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
      const k=3-i-j;
      PF+=pop(flag[i][j]&flag[j][i]);
      jumps+=Math.min(pop(flag[i][j]^flag[i][k]),pop(flag[j][i]^flag[j][k]));
    }
    // rho+Delta/2=(2PF+jumps)/(12*N); mu=U/(3*N), m=3.
    const left=(2*PF+jumps)*N, right=2*U*Math.max(0,U-N);
    check(left>=right,"random-face simultaneous pair discrepancy");
    if(right>0){positiveRight++;if(left===right)tightPositive++;}
    graphs++;
  }
  return {graphs,positiveRight,tightPositive};
}

function densityControls(){
  let graphBounds=0,patternBounds=0;
  for(let n=1;n<=6;n++){
    const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    const subsets=Array.from({length:1<<n},(_,M)=>({M,k:pop(M),edges:pairs.reduce((v,[i,j],l)=>v+((((1<<i)&M)&&((1<<j)&M))?1<<l:0),0)}));
    for(let G=0;G<(1<<pairs.length);G++){
      let alpha=0;
      for(const s of subsets)if(s.k>alpha&&!(s.edges&G))alpha=s.k;
      check(alpha*(2*pop(G)+n)>=n*n,"independent set lower bound for directed-cover misses");
      graphBounds++;
    }
  }
  for(const t of [2,4])for(let code=1;code<3**t;code++){
    const w=Array.from({length:t},(_,i)=>Math.floor(code/3**i)%3);
    const h=w.reduce((s,x)=>s+x,0),prod=w.reduce((s,x)=>s*x,1);
    for(let P=t;P<=t+3;P++){
      let covered=0,falling=1;
      for(let S=0;S<1<<t;S++){
        const absent=w.reduce((v,x,i)=>v+(((S>>i)&1)?x:0),0);
        covered+=(pop(S)%2?-1:1)*(h-absent)**P;
      }
      for(let j=0;j<t;j++)falling*=P-j;
      check(covered>=0&&covered<=falling*prod*h**(P-t),"pattern frequency injection bound");
      patternBounds++;
    }
  }
  return {graphBounds,patternBounds};
}
console.log(JSON.stringify({directionalBounds:[2,3,4].map(faces),tripleBudget:tripleBudget(),densityControls:densityControls()},null,2));
