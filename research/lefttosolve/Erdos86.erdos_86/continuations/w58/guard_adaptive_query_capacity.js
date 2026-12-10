"use strict";
function replay(){
 const check=(ok,msg)=>{if(!ok)throw Error(msg)};
 const out={schema:1,graphs:{},trees:0,adaptive_trees:0,leaves:0,data_layers:0,price_checks:0,score_erosion_checks:0,posterior_tail_checks:0,error_checks:0,positive_tail_bounds:0,positive_error_bounds:0};
 let seed=0x1ca2be93;const rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 const rat=(n,d=1)=>({n:BigInt(n),d:BigInt(d)}),add=(a,b)=>({n:a.n*b.d+b.n*a.d,d:a.d*b.d}),neg=a=>({n:-a.n,d:a.d}),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>({n:a.n*b.n,d:a.d*b.d}),le=(a,b)=>a.n*b.d<=b.n*a.d,lt=(a,b)=>a.n*b.d<b.n*a.d;
 function scan(n,a){let N=1<<n,e=0,z=0,f=0;for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))e+=a[i*N+x];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){let s=a[i*N+x]+a[i*N+(x^(1<<j))]+a[j*N+x]+a[j*N+(x^(1<<i))];if(!s)z++;if(s===4)f++}return {e,z,f,E:n*N/2,F:n*(n-1)*N/8}}
 function graphs(n){let N=1<<n,es=[];for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))es.push([i,x]);let gs=[];
  if(n<=3){for(let mask=0;mask<2**es.length;mask++){let a=new Uint8Array(n*N);for(let t=0;t<es.length;t++)if(mask&(1<<t)){let [i,x]=es[t];a[i*N+x]=a[i*N+(x^(1<<i))]=1}if(!scan(n,a).f)gs.push(a)}}
  else for(let t=0;t<48;t++){let a=new Uint8Array(n*N),ord=es.slice();for(let j=ord.length-1;j>0;j--){let k=rng()%(j+1);[ord[j],ord[k]]=[ord[k],ord[j]]}for(let [i,x] of ord){if(t%3===0&&rng()%4===0)continue;a[i*N+x]=a[i*N+(x^(1<<i))]=1;if(scan(n,a).f)a[i*N+x]=a[i*N+(x^(1<<i))]=0}gs.push(a)}return gs}
 function leafStats(n,a,i,fixed){
  let N=1<<n,D=Array.from({length:n},(_,j)=>j).filter(j=>j!==i&&!fixed.some(q=>q[0]===j)),m=D.length,M=1<<m,b0=new Uint8Array(m*M),b1=new Uint8Array(m*M),x0=0,g=0;
  for(let [j,b] of fixed)if(b)x0|=1<<j;
  for(let x=0;x<M;x++){let v=x0;for(let j=0;j<m;j++)if(x&(1<<j))v|=1<<D[j];g+=a[i*N+v];for(let j=0;j<m;j++){b0[j*M+x]=a[D[j]*N+v];b1[j*M+x]=a[D[j]*N+(v^(1<<i))]}}
  let l=[scan(m,b0),scan(m,b1)];check(l.every(s=>!s.f),"leaf square-free");
  out.leaves++;out.data_layers+=2;return {g,M,m,l};
 }
 function checkTree(n,a,i,root,leaves,adaptive){
  let r=leaves[0].length,m=n-r-1,M=1<<m,ls=leaves.map(f=>leafStats(n,a,i,f));out.trees++;if(adaptive)out.adaptive_trees++;
  let row=0;for(let x=0;x<(1<<n);x++)if(!(x&(1<<i)))row+=a[i*(1<<n)+x];
  check(ls.reduce((s,f)=>s+f.g,0)===row,"leaf partition and posterior mean");
  const total=leaves.length,L=rat(3,4),p=rat(root.e,root.E);
  for(let ell of [0,1,2,4]){
   let price=rat(ell,2),price2=rat(ell*(m-1),2*m);
   let P=sub(p,mul(price,rat(root.z,root.F)));
   let A=rat(0);
   const as=ls.map(f=>{let v=rat(0);for(let s of f.l)v=add(v,sub(L,sub(rat(s.e,s.E),mul(price2,rat(s.z,s.F)))));v=mul(v,rat(1,2));check(le(rat(0),v),"data layer deficits");A=add(A,v);return v});
   A=mul(A,rat(1,total));
   let erosion=mul(rat(r+1),add(rat(1,m),rat(ell,m-1)));
   check(le(A,add(sub(L,P),erosion)),"adaptive score erosion");out.score_erosion_checks++;
   for(let [b,B] of [[1,8],[1,5],[1,4],[17,64]]){
    if(4*B*(m-1)*b-m*b*b+b*B>B*B*(m-1))continue;
    const beta=rat(b,B),one=rat(1),c=rat(4*B*(m-1)+B-2*m*b,4*B*(m-1)),inv=rat(c.d,c.n);
    let tail=rat(0),err=rat(0);
    for(let z=0;z<total;z++){let g=rat(ls[z].g,M),q=sub(one,g),v=sub(g,sub(one,beta));if(lt(rat(0),v))tail=add(tail,v);err=add(err,le(g,q)?g:q);check(le(sub(beta,mul(as[z],inv)),q),"leaf occupancy cap")}
    tail=mul(tail,rat(1,total));err=mul(err,rat(1,total));
    check(le(tail,mul(A,inv)),"posterior tail");out.posterior_tail_checks++;
    const lower=sub(mul(beta,rat(row,1<<(n-1))),mul(A,inv));
    check(le(lower,mul(sub(one,beta),err)),"Bayes error");out.error_checks++;
    if(lt(rat(0),lower))out.positive_error_bounds++;
    if(lt(rat(0),tail))out.positive_tail_bounds++;
    out.price_checks++;
   }
  }
 }
 for(let n=3;n<=5;n++){
  let gs=graphs(n);out.graphs[n]=gs.length;
  for(let a of gs){const root=scan(n,a);
   for(let i=0;i<n;i++){let js=Array.from({length:n},(_,j)=>j).filter(j=>j!==i);checkTree(n,a,i,root,[[]],false);
    if(n>=4)for(let j of js)checkTree(n,a,i,root,[[[j,0]],[[j,1]]],false);
    if(n>=5)for(let j of js)for(let j0 of js.filter(x=>x!==j))for(let j1 of js.filter(x=>x!==j))checkTree(n,a,i,root,[[[j,0],[j0,0]],[[j,0],[j0,1]],[[j,1],[j1,0]],[[j,1],[j1,1]]],j0!==j1);
   }
  }
 }
 return out
}
console.log(JSON.stringify(replay()));
