"use strict";
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;}
function factors(n){const d=[];for(let k=1;k<=n;++k)if(n%k===0)d.push(k);return d;}
function phi(n){let v=0;for(let k=1;k<=n;++k)if(gcd(k,n)===1)++v;return v;}
function run(X,L,D,starts) {
  const H=X*L,occ=new Map(),support=[],deg=new Map(),div=Array.from({length:X+1},(_,i)=>i?factors(i):[]);
  const phiTable=Array.from({length:X+1},(_,i)=>i?phi(i):0);
  for(let e=Math.floor(X/2)+1;e<=X;++e)for(let h=e;h<=H;h+=e)occ.set(h,(occ.get(h)||0)+1);
  const present=new Set(D), selected=Array(H+1).fill(0);
  for(const d of D)for(let h=d;h<=H;h+=d)++selected[h];
  for(let i=0;i<D.length;++i){
    const e=D[i],begin=starts[i];
    if(e<=X/2||e>X||begin<0||begin+(L-1)*e>=H)throw Error("out of span");
    const row=Array.from({length:L},(_,j)=>begin+j*e);support.push(row);
    for(const x of row)deg.set(x,(deg.get(x)||0)+1);
  }
  const all=[...deg.keys()],m=D.length,M=Array(X+1).fill(0);
  for(const d of D)for(const b of div[d])++M[b];
  let largestScaled=0,tests=0,doubleSum=0;
  const contributions=new Map();
  for(let i=0;i<m;++i){
    const e=D[i],a=starts[i];
    for(const u of all){
      let exact=0,numerator=0;
      const common=gcd(e,a-u);
      for(const b of div[common])numerator+=(e/b)*phiTable[b];
      for(const v of support[i])if(v!==u)exact+=occ.get(Math.abs(v-u))||0;
      if(exact*e>8*L*numerator)throw Error("complementary quotient inequality");
      contributions.set(i+","+u,exact);
      largestScaled=Math.max(largestScaled,exact*e/(L*numerator));++tests;
    }
  }
  for(let i=0;i<m;++i)for(const row of support)for(const u of row)
    doubleSum+=contributions.get(i+","+u);
  let gcdEnergy=0,byClass=0;
  for(let b=1;b<=X;++b){
    let inner=0;for(const d of D)inner+=gcd(b,d);
    gcdEnergy+=M[b]*inner/b;
  }
  for(let g=1;g<=X;++g){
    let inner=0;for(let k=1;k*g<=X;++k)inner+=M[g*k]/k;
    byClass+=phiTable[g]/g*M[g]*inner;
  }
  if(Math.abs(gcdEnergy-byClass)>1e-8)throw Error("gcd energy rearrangement");
  const totalDivisors=D.reduce((sum,d)=>sum+div[d].length,0);
  if(doubleSum>8*(L*L*gcdEnergy+L*m*totalDivisors)+1e-8)
    throw Error("two-row energy inequality");
  const pairs=all.reduce((s,u)=>s+all.reduce((t,v)=>t+(v===u?0:selected[Math.abs(v-u)]),0),0);
  let congr=0;
  for(const d of D){
    const freq=Array(d).fill(0);for(const u of all)++freq[u%d];
    congr+=freq.reduce((s,v)=>s+v*v,0);
  }
  if(congr!==m*all.length+pairs)throw Error("energy exact decomposition");
  return {X,L,rows:m,sites:all.length,pointRowTests:tests,restrictedDivisorPairs:pairs,
    rowPairSum:doubleSum,congruenceEnergy:congr,maximumObservedNormalizedGapSum:largestScaled};
}
function main(){
  const specs=[[23,12,1],[37,16,2],[61,12,3],[89,18,4],[127,16,5]];
  return {examples:specs.map(([X,L,seed])=>{
    const D=[],A=[];for(let d=Math.floor(X/2)+1;d<=X;++d)if((d+seed)%4!==0){
      D.push(d);const room=X*L-1-(L-1)*d;
      A.push(seed%2?(Math.imul(d,143)+73*seed)%(room+1):Math.min(room,Math.floor((X-d)*L/2)));
    }
    return run(X,L,D,A);
  })};
}
if(require.main===module)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={run};
