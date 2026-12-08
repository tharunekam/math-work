// Exact six-vertex example: a chordless active four-cycle, repaired by one compatible inactive upper.
const labels=(n,k)=>Array.from({length:1<<n},(_,i)=>i).filter(x=>x.toString(2).replace(/0/g,'').length===k);
const bd=(rs,cs)=>rs.map(r=>cs.map(c=>{const d=c^r;if((r&c)!==r||!d||(d&(d-1)))return 0;return ((c&(d-1)).toString(2).replace(/0/g,'').length%2)?-1:1;}));
const mul=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((s,x,i)=>s+x*b[i][j],0)));
const zero=a=>a.every(r=>r.every(x=>x===0));
const rank=a=>{let b=a.map(r=>r.map(BigInt)),r=0;for(let j=0;j<b[0].length&&r<b.length;j++){let i=b.findIndex((v,k)=>k>=r&&v[j]!==0n);if(i<0)continue;[b[i],b[r]]=[b[r],b[i]];for(let k=r+1;k<b.length;k++){if(b[k][j]===0n)continue;let x=b[k][j],p=b[r][j];for(let l=j;l<b[k].length;l++)b[k][l]=p*b[k][l]-x*b[r][l];}r++;}return r;};
const det=a=>{if(!a.length)return 1n;let b=a.map(r=>r.map(BigInt)),s=1n,d=1n;for(let j=0;j<b.length-1;j++){let i=b.findIndex((v,k)=>k>=j&&v[j]!==0n);if(i<0)return 0n;if(i!==j){[b[i],b[j]]=[b[j],b[i]];s=-s;}let p=b[j][j];for(let k=j+1;k<b.length;k++){for(let l=j+1;l<b[k].length;l++){let x=p*b[k][l]-b[k][j]*b[j][l];if(x%d!==0n)throw Error('nonexact division');b[k][l]=x/d;}b[k][j]=0n;}d=p;}return s*b.at(-1).at(-1);};
function* combinations(n,k,start=0,prefix=[]){if(k===0){yield prefix;return;}for(let i=start;i<=n-k;i++)yield* combinations(n,k-1,i+1,[...prefix,i]);}
const unitRows=(rows,cols)=>{let m=bd(rows,cols);for(const ii of combinations(rows.length,cols.length)){const d=det(ii.map(i=>m[i]));if(d===1n||d===-1n)return {rows:ii.map(i=>rows[i]),cols,det:Number(d)};}throw Error('no unit maximal minor');};
const assert=(b,msg)=>{if(!b)throw Error(msg);};
const r=3,R=labels(6,2),M=labels(6,3),U=labels(6,4),H=M.filter(x=>(x&r)===r),G=M.filter(x=>(x&r)!==r),Q=[15,27,51,39],P=[29,30,45,46,53,57],Dcols=[...P,...Q],extra=54;
const A=bd(R,M),D=bd(M,Dcols),AG=bd(R.filter(x=>x!==r),G),D0=bd(G,P),D1=bd(G,[...P,extra]),L=bd(H,Q);
assert(zero(mul(A,D))&&zero(mul(AG,D0))&&zero(mul(AG,D1)),'compatibility');
const ranks={A:rank(A),D:rank(D),AG:rank(AG),D0:rank(D0),D1:rank(D1),L:rank(L)};
assert(ranks.A+ranks.D===M.length&&ranks.AG+ranks.D1===G.length&&ranks.D0+1===ranks.D1,'ranks');
assert(zero(mul(A,bd(M,[extra]))),'extra not compatible');
const E=bd(U,[31,55]),chord=23,ci=U.indexOf(chord),capWeights=[E[ci][1],-E[ci][0]],sum=E.map(row=>row.reduce((s,x,i)=>s+x*capWeights[i],0));
assert(sum[ci]===0&&zero(mul(bd(M,U),sum.map(x=>[x]))),'cap cancellation');
const cycle=Q.map(x=>sum[U.indexOf(x)]),fill=[...P,extra].map(x=>-sum[U.indexOf(x)]);
assert(cycle.every(x=>Math.abs(x)===1)&&zero(mul(L,cycle.map(x=>[x]))),'primitive link cycle');
assert(sum.every((x,i)=>x===0||Q.includes(U[i])||P.includes(U[i])||U[i]===extra),'unsupported cap term');
assert(JSON.stringify(mul(bd(M,Q),cycle.map(x=>[x])))===JSON.stringify(mul(bd(M,[...P,extra]),fill.map(x=>[x]))),'fill mismatch');
const fullUnit=unitRows(M,Dcols),residualUnit=unitRows(G,[...P,extra]);
console.log(JSON.stringify({encoding:'six vertices 0..5, bitmask faces',r,H,G,Q,P,extra,chord,caps:[31,55],capWeights,cycle,fill,ranks,fullUnit,residualUnit,residualHomologyRankBefore:G.length-ranks.AG-ranks.D0,residualHomologyRankAfter:G.length-ranks.AG-ranks.D1},null,2));
