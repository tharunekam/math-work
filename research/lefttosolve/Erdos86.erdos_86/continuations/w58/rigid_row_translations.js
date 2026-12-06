"use strict";

function check(value,message) {
  if(!value) throw Error(message);
}

function popcount(x) {
  let k=0;
  while(x) { x&=x-1; k++; }
  return k;
}
function rng(seed) {
  let word=seed>>>0;
  return ()=>{word^=word<<13;word^=word>>>17;word^=word<<5;return word>>>0;};
}
function flatSpan(i,j,h) {
  const a=1<<i,b=1<<j;
  return h===0 || h===a || h===b || h===(a^b);
}
function smallRows(n,mask) {
  const N=1<<n;
  return Array.from({length:n},(_,i)=>Uint8Array.from({length:N},(_,x)=>{
    const pos=(x&((1<<i)-1))|((x>>>(i+1))<<i);
    return (mask>>>(i*N/2+pos))&1;
  }));
}
function parallel(rows,i,j,x) {
  return rows[i][x]&&rows[i][x^(1<<j)];
}
function free(rows) {
  const n=rows.length,N=1<<n;
  for(let i=0;i<n;i++) for(let j=0;j<i;j++) for(let x=0;x<N;x++) {
    if(parallel(rows,i,j,x)&&parallel(rows,j,i,x)) return false;
  }
  return true;
}
function hadamard(v) {
  for(let h=1;h<v.length;h*=2) for(let x=0;x<v.length;x+=2*h) {
    for(let k=0;k<h;k++) {
      const a=v[x+k],b=v[x+h+k];v[x+k]=a+b;v[x+h+k]=a-b;
    }
  }
}
function correlation(rows,i,j) {
  const N=1<<rows.length;
  const a=Int32Array.from({length:N},(_,x)=>parallel(rows,i,j,x));
  const b=Int32Array.from({length:N},(_,x)=>parallel(rows,j,i,x));
  hadamard(a);hadamard(b);
  for(let x=0;x<N;x++) a[x]*=b[x];
  hadamard(a);
  for(let x=0;x<N;x++) {
    check(a[x]>=0 && a[x]%N===0,"nonnegative integral correlation");a[x]/=N;
  }
  return a;
}
function direct(rows,i,j,h) {
  let count=0;
  for(let x=0;x<1<<rows.length;x++) count+=Number(parallel(rows,i,j,x)&&parallel(rows,j,i,x^h));
  return count;
}
function small() {
  const n=3,N=8,even=[0,3,5,6];
  let graphs=0,translated=0,forbiddenChecks=0,rigid=0,strong=0;
  for(let mask=0;mask<4096;mask++) {
    const rows=smallRows(n,mask);if(!free(rows)) continue;graphs++;
    const corr=new Map();let all=true,actualFeasible=0;
    for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
      const c=correlation(rows,i,j);corr.set(8*i+j,c);
      for(let h=0;h<N;h++) {
        check(c[h]===direct(rows,i,j,h),"complete direct shift check");
        if(flatSpan(i,j,h)) check(c[h]===0,"square invariant subgroup");
        else if(c[h]===0) all=false;
        forbiddenChecks++;
      }
    }
    for(const a of even) for(const b of even) for(const c of even) {
      const z=[a,b,c];let allowed=true,global=true;
      for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
        const delta=z[i]^z[j];
        if(corr.get(8*i+j)[delta]) allowed=false;
        if(!flatSpan(i,j,delta))global=false;
      }
      const shifted=rows.map((r,i)=>Uint8Array.from({length:N},(_,x)=>r[x^z[i]]));
      check(free(shifted)===allowed,"actual feasible row shifts");
      const common=Array.from({length:N},(_,v)=>v).some(v=>z.every((zi,i)=>zi===v||zi===(v^(1<<i))));
      check(common===global,"axiswise common-shift characterization");
      if(global)check(allowed,"global translates allowed");
      if(all)check(allowed===global,"all covered differences force common shift");
      if(allowed) actualFeasible++;
      translated++;
    }
    if(all) {check(actualFeasible===8,"eight even lift tuples");strong++;}
    if(actualFeasible===8)rigid++;
  }
  return {graphs,translated,forbiddenChecks,strong,rigid};
}
function example(n,seed) {
  const N=1<<n,next=rng(seed),spin=Uint8Array.from({length:N},()=>next()>>>31);
  const rows=Array.from({length:n},(_,i)=>Uint8Array.from({length:N},(_,x)=>{
    const twist=popcount(x&((1<<i)-1))%2;
    return 1^(spin[x]^spin[x^(1<<i)]^twist);
  }));
  check(free(rows),"switched graph square exclusion");
  let fullOutside=0,unsupported=0,min=Infinity,checked=0,spanZeros=0,edges=0;
  const dir=rows.map(r=>r.reduce((s,v)=>s+v,0)/2);
  for(const x of dir)edges+=x;
  for(let i=0;i<n;i++) for(let j=0;j<i;j++) {
    const c=correlation(rows,i,j);
    for(let h=0;h<N;h++) {
      if(flatSpan(i,j,h)) {check(c[h]===0,"forced zero shift");spanZeros++;}
      else {fullOutside++;if(c[h]===0)unsupported++;if(c[h]<min) min=c[h];}
      if(h===0||h===N-1||h===((13*i+43*j)%N)) {
        check(c[h]===direct(rows,i,j,h),"direct check of transform");checked++;
      }
    }
    if(c.every((v,h)=>flatSpan(i,j,h)||v>0))
      check(4*dir[i]*dir[j]>=N-4,"sumset counting bound");
  }
  return {n,seed,edges,fullOutside,unsupported,min,checked,spanZeros};
}
function exactMatching() {
  const requested=[[0,1],[2,3],[4,6],[5,7]];
  let choices=0;
  for(let s=0;s<256;s++) {
    const spin=x=>(s>>>x)&1;
    const good=requested.every(([x,y])=>{
      const axis=(x^y)===1?0:1;
      return (spin(x)^spin(y)^(popcount(x&((1<<axis)-1))%2))===0;
    });
    if(good) choices++;
  }
  check(choices===16,"uniform probability of planted matching");
  return {spinAssignments:256,matchingRealizations:choices};
}
function affinePairs() {
  const n=3,N=8,byAxis=[[],[]];
  for(let a=1;a<N;a++) for(let b=1;b<N;b++) for(let c=1;c<N;c++) {
    const cols=[a,b,c],lin=Array.from({length:N},(_,x)=>(x&1?a:0)^(x&2?b:0)^(x&4?c:0));
    if(new Set(lin).size!==N) continue;
    for(let i=0;i<2;i++) {
      if(popcount(cols[i])!==1) continue;
      const dir=Math.log2(cols[i]);
      for(let t=0;t<N;t++) byAxis[i].push({dir,other:cols[1-i],values:lin.map(x=>x^t)});
    }
  }
  const deg=new Int8Array(N);
  let pairs=0,allSquares=0,forests=0,squares=0;
  for(const f of byAxis[0]) for(const g of byAxis[1]) {
    let good=0;
    for(let x=0;x<N;x++) {
      const fv=f.values[x],gv=g.values[x],fa=1<<f.dir,ga=1<<g.dir;
      const geom=f.dir!==g.dir && (f.other===ga || f.other===(fa^ga))
        && (g.other===fa || g.other===(fa^ga)) && flatSpan(f.dir,g.dir,fv^gv);
      // With two distinct edge directions the four edges are distinct. A cycle
      // occurs precisely if their endpoints all have even incidence.
      deg.fill(0);
      for(const v of [fv,fv^f.other]) {deg[v]++; deg[v^fa]++;}
      for(const v of [gv,gv^g.other]) {deg[v]++; deg[v^ga]++;}
      const cycle=f.dir!==g.dir && deg.every(v=>v===0 || v===2);
      check(geom===cycle,"affine quotient rows' source square");
      if(cycle) {good++;squares++;} else forests++;
    }
    check(good===N || good<=N/2,"at least half of roots request a forest");
    if(good===N) allSquares++;
    pairs++;
  }
  return {lifts:byAxis.map(v=>v.length),pairs,allSquares,squares,forests};
}
function pairSampling() {
  const m=4,perms=[];
  for(let a=1;a<4;a++)for(let b=1;b<4;b++)if(a!==b)for(let t=0;t<4;t++) {
    perms.push([t,t^a,t^b,t^a^b]);
  }
  check(perms.length===24,"affine row group");
  let rowMasks=0,pairs=0,differenceSums=0;
  for(let mask=0;mask<16;mask++) {
    const e=popcount(mask);rowMasks++;
    for(let x=0;x<m;x++)for(let y=0;y<m;y++)if(x!==y) {
      const hits=perms.filter(p=>(mask>>p[x]&1)&&(mask>>p[y]&1)).length;
      check(hits*m*(m-1)===perms.length*e*(e-1),"affine pair sample without replacement");
      check(hits*m*m<=perms.length*e*e,"pair sampling upper bound");
      pairs++;
    }
  }
  for(let mask=0;mask<256;mask++) {
    let sum=0;
    for(let u=0;u<8;u++)for(let x=0;x<8;x++)sum+=(mask>>x&1)*(mask>>(x^u)&1);
    check(sum===popcount(mask)**2,"opposite pair mass over all differences");
    differenceSums++;
  }
  return {affineGroup:perms.length,rowMasks,pairs,differenceSums};
}
function quarticBound() {
  let tuples=0,equalities=0;
  for(let n=2;n<=7;n++) {
    function visit(weights,remaining) {
      if(weights.length<n) {
        for(let k=0;k<=remaining;k++)visit([...weights,k],remaining-k);
        return;
      }
      const s=weights.reduce((a,b)=>a+b,0);
      let pairs=0;
      for(let i=0;i<n;i++)for(let j=0;j<i;j++)pairs+=weights[i]**2*weights[j]**2;
      check(16*pairs<=s**4,"quartic row-mass bound");
      if(s>0 && 16*pairs===s**4) {
        const active=weights.filter(v=>v>0);
        check(active.length===2&&active[0]===active[1],"quartic positive equality");
        equalities++;
      }
      tuples++;
    }
    visit([],8);
  }
  return {tuples,equalities};
}
const examples=[9,10,11].map(n=>example(n,0x451928+n));
check(examples[2].unsupported===0,"explicit eleven-dimensional rigid example");
console.log(JSON.stringify({q3:small(),affinePairs:affinePairs(),pairSampling:pairSampling(),quartic:quarticBound(),cosetMatching:exactMatching(),examples,kernelVerified:false},null,2));
