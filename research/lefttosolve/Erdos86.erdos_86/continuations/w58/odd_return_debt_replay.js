"use strict";
function replay(){
"use strict";
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){let t=a%b;a=b;b=t}return a};
function F(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}if(b===0n)throw Error("zero denominator");const g=gcd(a,b);return [a/g,b/g]}
const zero=F(0),one=F(1),half=F(1,2);
const add=(x,y)=>F(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),sub=(x,y)=>F(x[0]*y[1]-y[0]*x[1],x[1]*y[1]),mul=(x,y)=>F(x[0]*y[0],x[1]*y[1]),div=(x,y)=>F(x[0]*y[1],x[1]*y[0]);
const le=(x,y)=>x[0]*y[1]<=y[0]*x[1],eq=(x,y)=>le(x,y)&&le(y,x),sq=x=>mul(x,x),sum=xs=>xs.reduce(add,zero),min=(x,y)=>le(x,y)?x:y;
const matmul=(A,B)=>A.map(r=>B[0].map((_,j)=>sum(r.map((x,k)=>mul(x,B[k][j])))));
const dot=(x,y)=>sum(x.map((v,i)=>mul(v,y[i])));
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k};
const stats={tables:0,positive_tables:0,marked_tests:0,retention_expectations:0,odd_trace_tests:0,tail_contraction_tests:0,actual_graphs:0,actual_replacements:0,ratio_graphs:0,small_gap_tables:0,triangle_free_tables:0};
function table(a,w,actual=null,checkOutcomes=false){
  const n=a.length, N=1<<n,A=a.reduce((s,x)=>s+x,0),D=w.map(r=>r.reduce((s,x)=>s+x,0)),M=D.reduce((s,x)=>s+x,0)/2;
  const vals=Array.from({length:N},(_,s)=>{let z=0;for(let i=0;i<n;i++)if(s>>i&1){z+=a[i];for(let j=0;j<i;j++)if(s>>j&1)z-=w[i][j]}return z});
  stats.tables++;
  if(actual)for(let s=0;s<N;s++){assert(vals[s]===actual[s],"actual replacement");stats.actual_replacements++}
  if(!M)return;
  stats.positive_tables++;
  const B=Math.max(...vals),E=F(4*B-2*A+M,M);
  assert(le(zero,E),"nonnegative debt");if(le(E,F(1,4)))stats.small_gap_tables++;
  const ids=D.map((d,i)=>i).filter(i=>D[i]>0),mu=ids.map(i=>F(D[i],2*M)),p=ids.map(i=>ids.map(j=>F(w[i][j],D[i])));
  const m=ids.length, W=p.map(row=>row.map((x,j)=>div(x,mu[j])));
  const avg=f=>dot(mu,f);
  const Q=g=>sum(mu.map((u,i)=>mul(mul(u,g[i]),dot(p[i],g))));
  const tr=A=>sum(A.map((r,i)=>r[i]));
  assert(eq(sum(mu),one),"marginal");
  let P=p;
  for(let l=1;l<=3;l++){
    const Wl=P.map(row=>row.map((x,j)=>div(x,mu[j])));
    const T=tr(matmul(matmul(P,p),P));
    const Tdirect=avg(Wl.map(row=>Q(row)));
    assert(eq(T,Tdirect),"odd trace identity");
    if(l===1&&eq(T,zero))stats.triangle_free_tables++;
    for(let k of [1,2,4,8]){
      const K=F(k),g0=W.map(row=>row.map(x=>min(x,K))),gL=Wl.map(row=>row.map(x=>min(x,K)));
      const tail0=sub(one,avg(g0.map(avg))),tailL=sub(one,avg(gL.map(avg)));
      assert(le(zero,tailL)&&le(tailL,tail0),"tail contraction");stats.tail_contraction_tests++;
      for(let i=0;i<m;i++){
        const g=gL[i].map(x=>div(x,K)),c=avg(g),cov=sub(Q(g),sq(c));
        assert(le(sub(zero,E),cov),"marked covariance");stats.marked_tests++;
        if(checkOutcomes&&l===1&&k===2){
          const h=Array(n).fill(zero);ids.forEach((id,j)=>h[id]=sub(g[j],c));
          let es=[];
          for(let sgn of [-1,1]){
            const t=h.map(x=>add(half,mul(F(sgn,2),x)));
            let ef=zero;
            for(let s=0;s<N;s++){
              let pr=one;
              for(let j=0;j<n;j++)pr=mul(pr,s>>j&1?t[j]:sub(one,t[j]));
              ef=add(ef,mul(pr,F(vals[s])));
            }
            assert(le(ef,F(B)),"retention cap");es.push(ef);stats.retention_expectations++;
          }
          const mid=F(2*A-M,4);
          assert(eq(mul(half,add(es[0],es[1])),sub(mid,mul(F(M,4),cov))),"actual sign expectation");
        }
      }
      const lower=sub(sq(sub(one,tail0)),mul(E,sq(K)));
      assert(le(lower,T),"odd trace debt");stats.odd_trace_tests++;
    }
    P=matmul(P,p);
  }
}
let seed=602121;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
for(let m=0;m<729;m++){let n=4,w=Array.from({length:n},()=>Array(n).fill(0)),x=m;for(let i=0;i<n;i++)for(let j=0;j<i;j++){w[i][j]=w[j][i]=x%3;x=Math.floor(x/3)}table([2,-1,3,0],w)}
for(let n=3;n<=7;n++)for(let t=0;t<10;t++){let a=Array.from({length:n},()=>rand()%13-6),w=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<n;i++)for(let j=0;j<i;j++)w[i][j]=w[j][i]=rand()%9;table(a,w)}
for(let n=4;n<=12;n++)for(let bip of [false,true]){
  const w=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i!==j&&(!bip||(i%2)!==(j%2))?2:0));
  const a=w.map(r=>r.reduce((s,x)=>s+x,0)/2);table(a,w);
}
function cube(n){
  const edges=[],idx=new Map(),faces=[];
  for(let i=0;i<n;i++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)){idx.set(i+":"+x,edges.length);edges.push([i,x])}
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)&&!(x>>j&1)){
    const ee=[idx.get(i+":"+x),idx.get(i+":"+(x|1<<j)),idx.get(j+":"+x),idx.get(j+":"+(x|1<<i))];
    faces.push([i,j,ee]);
  }
  function measure(mask){let a=Array(n).fill(-(1<<(n-2))),w=Array.from({length:n},()=>Array(n).fill(0));edges.forEach(([i],e)=>{if(mask>>BigInt(e)&1n)a[i]++});for(let [i,j,ee] of faces){let v=ee.reduce((s,e)=>s+Number(mask>>BigInt(e)&1n),0);if(v===4)return null;if(v===0){w[i][j]++;w[j][i]++}}return {a,w}}
  function run(mask){let q=measure(mask);if(!q)return;stats.actual_graphs++;let A=q.a.reduce((s,x)=>s+x,0),M=q.w.flat().reduce((s,x)=>s+x,0)/2,ratio=A>0&&M>0,ae=ratio?M:1,we=ratio?A:1;if(ratio)stats.ratio_graphs++;let actual=[];
    for(let s=0;s<1<<n;s++){let g=0n;edges.forEach(([i,x],e)=>{if(s>>i&1?(mask>>BigInt(e)&1n)!==0n:pop(x)%2===0)g|=1n<<BigInt(e)});let z=measure(g);assert(z!==null,"square-free");actual.push(ae*z.a.reduce((s,x)=>s+x,0)-we*z.w.flat().reduce((s,x)=>s+x,0)/2)}
    table(q.a.map(x=>x*ae),q.w.map(r=>r.map(x=>x*we)),actual,ratio)
  }
  if(n===3){for(let x=0;x<1<<edges.length;x++)run(BigInt(x))}
  else {for(let t=0;t<12;t++){let order=edges.map((_,i)=>i);for(let i=order.length-1;i>0;i--){let j=rand()%(i+1);[order[i],order[j]]=[order[j],order[i]]}let g=0n;for(let e of order){let h=g|1n<<BigInt(e);if(measure(h))g=h}run(g)}if(n===5)run(0xb6df79ef7a97e95cbff4n)}
}
cube(3);cube(4);cube(5);
return stats;
}
console.log(JSON.stringify(replay(),null,2));
