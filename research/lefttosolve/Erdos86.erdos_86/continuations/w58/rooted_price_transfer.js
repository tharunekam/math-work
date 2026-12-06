"use strict";
// node rooted_price_transfer.js; exact integer arithmetic throughout.
const check=(b,m)=>{if(!b)throw Error(m);},pc=x=>{let s=0;for(;x;x&=x-1)s++;return s;};
const C=(n,k)=>{if(k<0||k>n)return 0;let r=1;for(let j=1;j<=k;j++)r=r*(n+1-j)/j;return r;};
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function f(n,d=1){check(Number.isSafeInteger(n)&&Number.isSafeInteger(d)&&d>0,"bad fraction");const z=gcd(Math.abs(n),d);return [n/z,d/z];}
const add=(a,b)=>f(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],le=(a,b)=>a[0]*b[1]<=b[0]*a[1],abs=a=>[Math.abs(a[0]),a[1]];
const peak=n=>f(C(n,n>>1),2**n);
function cube(n){const N=1<<n,axes=Array.from({length:n},(_,i)=>i),ix=Array.from({length:N},()=>Array(n)),pairs=[];let ec=0;
 for(const i of axes)for(let x=0;x<N;x++)if(!(x>>i&1))ix[x][i]=ix[x|1<<i][i]=ec++;
 for(const i of axes)for(let j=i+1;j<n;j++)pairs.push([i,j]);
 return {n,N,axes,ix,pairs,ec};}
let adjacentRadiusChecks = 0;
function roots(g,q,x,first){
 const {n,N,axes,pairs}=g,tot=Array.from({length:n+1},()=>({fp:0,fd:0,fv:0,fq:0,lp:0,ld:0,lv:0,lq:0}));
 for(let S=0;S<N;S++){const m=pc(S),a=tot[m];for(let t=S;;t=(t-1)&S){const u=x^t;
   for(const i of axes)if(first<0||i===first){a.lp+=q[u][i];a.ld++;if(S>>i&1){a.fp+=q[u][i];a.fd++;}}
   for(const [i,j] of pairs)if(first<0||i===first||j===first){const z=+(q[u][i]+q[u][j]+q[u^1<<i][j]+q[u^1<<j][i]===0);
      a.lv+=z;a.lq++;if((S>>i&1)&&(S>>j&1)){a.fv+=z;a.fq++;}}
  if(!t)break;}}
 const uP=m=>f(tot[m].fp,tot[m].fd),uV=m=>f(tot[m].fv,tot[m].fq),outs=[], commonFaceEdges=[];
 for(let r=2;r<=n;r++){let lp=f(tot[r].lp,tot[r].ld),lv=f(tot[r].lv,tot[r].lq);
   let ep=f(0),ev=f(0),pAtV=f(0),vAtP=f(0);
   for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){let x=+(i>=r),y=+(j>=r),wt=f(1,n*(n-1));
    ep=add(ep,mul(wt,uP(r+x)));ev=add(ev,mul(wt,uV(r+x+y)));
    pAtV=add(pAtV,mul(wt,uP(r+x+y)));vAtP=add(vAtP,mul(wt,uV(r+x)));
   }
   check(eq(lp,ep)&&eq(lv,ev),"two exact mixtures");
   const common=f(n-r,2*n);
   check(le(abs(sub(lp,pAtV)),mul(common,peak(r-1))),"edge size-alignment");
   check(le(abs(sub(lv,vAtP)),mul(common,peak(r-2))),"vacancy size-alignment");
   outs.push([lp,lv]);
   commonFaceEdges.push(pAtV);
 }
 for (let r = 2; r <= n; r++) {
   const current = outs[r-2][0];
   const next = r === n ? current : outs[r-1][0];
   const aligned = add(mul(f(r-1,n-1),current),mul(f(n-r,n-1),next));
   check(eq(aligned,commonFaceEdges[r-2]),"common face by positive adjacent-radius mixing");
   adjacentRadiusChecks++;
 }
 return outs;
}
const prices=[f(-2),f(-3,4),f(-1,5),f(0),f(1,7),f(1),f(19)],global=new Map(),local=new Map(),rows=[];
for(let n=2;n<=4;n++){const g=cube(n),masks=n<=3?Array.from({length:2**g.ec},(_,x)=>BigInt(x)):[0n,0xe7dbe77en,0x6bd69bcdn,0x15031044n,0x300c3068n,0x6f9f54fcn];let graphs=0,tests=0;
 for(const mask of masks){const q=g.ix.map(r=>r.map(id=>Number(mask>>BigInt(id)&1n)));let good=true;for(let u=0;u<g.N;u++)for(const [i,j]of g.pairs)if(q[u][i]&&q[u][j]&&q[u^1<<i][j]&&q[u^1<<j][i])good=false;if(!good)continue;graphs++;
 for(let x=0;x<g.N;x++)for(let t=-1;t<n;t++){const scores=roots(g,q,x,t);tests+=scores.length;
   if(t===-1){for(let j=0;j<prices.length;j++)for(let z=0;z<scores.length;z++){const r=z+2,[a,b]=scores[z],v=sub(a,mul(prices[j],b)),k=[n,r,j].join(":");if(!local.has(k)||le(local.get(k),v))local.set(k,v);
     if(r===n&&x===0){const id=[n,j].join(":");if(!global.has(id)||le(global.get(id),v))global.set(id,v);}}}
 }}
 rows.push({n,graphs,rootAxisRadiusCases:tests,complete:n<=3});}
let priceChecks=0;for(let n=2;n<=3;n++)for(let r=2;r<=n;r++)for(let j=0;j<prices.length;j++){
 const h=local.get([n,r,j].join(":")),q=global.get([r,j].join(":")),h0=global.get([n,j].join(":")),b1=mul(abs(prices[j]),peak(r-2)),b2=peak(r-1),e=mul(f(n-r,2*n),le(b1,b2)?b1:b2);
 check(le(h0,h)&&le(h,add(q,e)),"global finite price estimate");priceChecks++;}
let tvChecks=0;for(let m=0;m<=24;m++){let s=0;for(let j=0;j<=m+1;j++)s+=Math.abs(2*C(m,j)-C(m+1,j));check(s===2*C(m,m>>1),"exact binomial TV");tvChecks++;}
// Validate the fixed-radius price obstruction on actual cloned Q4 odd seeds.
const outer=cube(4), seed=0xe7dbe77en;
const has=(x,i)=>Number(seed>>BigInt(outer.ix[x][i])&1n);
const liftChecks=[];
for(let n=8;n<=12;n++){const g=cube(n),blocks=Array.from({length:4},(_,i)=>g.axes.filter(j=>j%4===i)), bm=blocks.map(xs=>xs.reduce((s,i)=>s|(1<<i),0));
 const inner=(x,i)=>{const k=i%4,base=x&bm[k]&~(1<<i),l=pc(base);if(l===0)return true;if(l!==1)return false;
 const a=blocks[k].indexOf(31-Math.clz32(base)),b=blocks[k].indexOf(i),mod=blocks[k].length+(blocks[k].length%2?0:1);return (b-a+mod)%mod<=(mod-1)/2;};
 const parity=x=>bm.reduce((s,b,i)=>s|((pc(x&b)&1)<<i),0),v=Array.from({length:g.N},(_,x)=>g.axes.map(i=>+inner(x,i)*has(parity(x),i%4)));
 let flags=0;
 for(let x=0;x<g.N;x++){const bad=g.axes.filter(i=>!inner(x,i)).length,wt=pc(x),c=Math.ceil(n/4),b=Math.floor(n/4);check(2*bad<=c*wt,"bad axes");let nonodd=0,empty=0;
  for(const [i,j] of g.pairs){const card=v[x][i]+v[x][j]+v[x^(1<<i)][j]+v[x^(1<<j)][i];check(card<4,"lift squarefree");nonodd+=+(card%2===0);empty+=+(card===0);flags++;
    if(i%4!==j%4&&inner(x,i)&&inner(x,j))check(card===1||card===3,"two good axes preserve odd face");}
  check(nonodd<=bad*(n-1)+blocks.reduce((s,b)=>s+C(b.length,2),0),"local nonodd bound");
  const d=v[x].reduce((s,h)=>s+h,0);check(2*d>=b*(6-wt),"cloned row degree");
  for(const l of prices.filter(p=>p[0]>=0)){const actual=sub(f(d,n),mul(l,f(empty,g.pairs.length)));
    const low=sub(f(b*(6-wt),2*n),mul(l,add(f(c*wt,n),f(c-1,n-1))));check(le(low,actual),"local priced bound");}
 }liftChecks.push({n,vertices:g.N,rootedSquares:flags});
}
// Read the law of |R union K| directly from all labelled subsets of fixed size.
function checkDimensionKernels(n) {
  const counts = Array.from({length:n+1}, () =>
    Array.from({length:n+1}, () => Array(n+1).fill(0)));
  for (let subset=0; subset<2**n; subset++) {
    const r=pc(subset);
    for (let k=0;k<=n;k++) counts[r][k][pc(subset | ((1<<k)-1))]++;
  }
  let comparisons=0;
  for (let r=0;r<=n;r++) for (let k=0;k<=r && k<n;k++) {
    for (let d=0;d<=n;d++) {
      if (r===n) {
        check(counts[r][k+1][d]===counts[r][k][d],"terminal dimension law");
      } else {
        const left=(n-k)*counts[r][k+1][d]*C(n,r+1);
        const stay=(r-k)*counts[r][k][d]*C(n,r+1);
        const extend=(n-r)*counts[r+1][k][d]*C(n,r);
        check(left===stay+extend,"size law for k+1 marks");
      }
      comparisons++;
    }
  }
  return comparisons;
}
// Here the two ordered marks, independent of the fixed first-r axis set, are
// enumerated. All entries in the two dimension histograms use denominator n(n-1).
function checkWindowVariation(n){
  const rows=[];
  for(let r=0;r<=n;r++){
    const edge=Array(n+1).fill(0),face=Array(n+1).fill(0);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
      const a=r+Number(i>=r);
      edge[a]++;face[a+Number(j>=r)]++;
    }
    rows.push({edge,face});
  }
  let windows=0, boundedTestFunctions=0;
  for(let k=2;k<=n;k++){
    const diff=Array(n+1).fill(0);
    for(let R=k;R<=n;R++){
      let maxMove=0;
      for(let s=0;s<=n;s++){
        diff[s]+=rows[R].edge[s]-rows[R].face[s];
        let move=0;
        if(k<=s && s<=R) move+=s*(n-s);
        if(k<=s-1 && s-1<=R) move+=(n-s+1)*(n-s);
        maxMove=Math.max(maxMove,move);
      }
      const variation=diff.reduce((sum,a)=>sum+Math.max(0,a),0);
      check(variation===maxMove,"exact total variation on a radius window");
      check(variation<=n*(n-1),"window reciprocal-width cap");
      const w=R-k+1;
      check(variation*(w+1)>=w*(n-1)*(n-R),"mean-shift lower bound");
      if(n<=8){
        for(let test=0;test<2**(n+1);test++){
          let discrepancy=0;
          for(let s=0;s<=n;s++) if(test>>s&1) discrepancy+=diff[s];
          check(Math.abs(discrepancy)<=variation,"bounded dimension test");
          boundedTestFunctions++;
        }
      }
      windows++;
    }
  }
  return {windows,boundedTestFunctions};
}
let dimensionKernelChecks=0, radiusWindows=0, boundedDimensionTests=0;
for(let n=2;n<=12;n++) dimensionKernelChecks+=checkDimensionKernels(n);
for(let n=2;n<=32;n++){
  const checkCounts=checkWindowVariation(n);
  radiusWindows+=checkCounts.windows;
  boundedDimensionTests+=checkCounts.boundedTestFunctions;
}

process.stdout.write(JSON.stringify({adjacentRadiusChecks,dimensionKernelChecks,radiusWindows,boundedDimensionTests,cubes:rows,balancedBlockTests:liftChecks,finiteGlobalPriceChecks:priceChecks,binomialTotalVariationChecks:tvChecks,prices,kernelChecked:false},null,2)+"\n");
