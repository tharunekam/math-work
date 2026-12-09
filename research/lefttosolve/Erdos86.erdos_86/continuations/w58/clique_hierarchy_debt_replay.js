"use strict";
function replay(){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a||1n};
 const R=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),ge=(a,b)=>a[0]*b[1]>=b[0]*a[1],eq=(a,b)=>ge(a,b)&&ge(b,a),pow=(a,k)=>{let z=R(1);while(k--)z=mul(z,a);return z},sum=a=>a.reduce(add,R(0)),max=(a,b)=>ge(a,b)?a:b;
 const z=R(0),one=R(1);
 const out={tables:0,positive_tables:0,indicator_checks:0,support_recurrences:0,restricted_recurrences:0,clique_free_bounds:0,weighted_recurrences:0,actual_graphs:0,actual_ratio_graphs:0,actual_replacements:0,actual_small_gap:0};
 const check=(b,msg)=>{if(!b)throw Error(msg)};
 function stats(q,M,e=null){
   let m=q.length,d=q.map(row=>row.reduce((a,b)=>a+b,0)),D=d.reduce((a,b)=>a+b,0);out.tables++;if(!D)return;out.positive_tables++;
   if(e===null){let worst=0;for(let mask=0;mask<(1<<m);mask++){let x=0;for(let i=0;i<m;i++)for(let j=0;j<m;j++)x+=q[i][j]*((mask>>i&1)===(mask>>j&1)?1:-1);worst=Math.max(worst,-x)}e=R(worst,D)}
   const mu=d.map(x=>R(x,D)),W=q.map((row,i)=>row.map((x,j)=>d[i]&&d[j]?R(BigInt(x)*BigInt(D),BigInt(d[i])*BigInt(d[j])):z));
   for(let S=0;S<(1<<m);S++){let a=0,p=0;for(let i=0;i<m;i++)if(S>>i&1){a+=d[i];for(let j=0;j<m;j++)if(S>>j&1)p+=q[i][j]}check(ge(e,sub(pow(R(a,D),2),R(p,D))),"indicator debt");out.indicator_checks++}
   const full=(1<<m)-1,hi=d.reduce((a,x,i)=>a|((2*m*x>=D?1:0)<<i),0);
   function cliques(T,weighted){
     let t=Array.from({length:m+2},()=>z),fact=[1n];for(let i=1;i<=m+1;i++)fact.push(fact[i-1]*BigInt(i));
     function rec(list,next,w){t[list.length]=add(t[list.length],mul(w,R(fact[list.length])));for(let j=next;j<m;j++)if((T>>j&1)&&d[j]&&list.every(i=>q[i][j]>0)){let a=mul(w,mu[j]);if(weighted)for(let i of list)a=mul(a,W[i][j]);rec([...list,j],j+1,a)}}
     rec([],0,one);return t;
   }
   function recurrence(t,K,tail,kind,weighted=false){for(let s=1;s<=m;s++){if(!t[s-1][0])continue;let penalty=weighted?mul(e,pow(K,2*(s-1))):add(e,tail);let rhs=sub(div(pow(t[s],2),t[s-1]),mul(penalty,t[s-1]));if(!weighted)rhs=div(rhs,K);check(ge(t[s+1],rhs),kind);out[kind]++}}
   let t=cliques(full,false);
   for(let k of [1,2,4,8,16]){let K=R(k),tail=z;for(let i=0;i<m;i++)for(let j=0;j<m;j++)tail=add(tail,mul(mul(mu[i],mu[j]),max(z,sub(W[i][j],K))));recurrence(t,K,tail,"support_recurrences")}
   let K=R(4*m*m*M,D),u=cliques(hi,false);check(ge(u[1],R(1,2)),"high marginal mass");for(let i=0;i<m;i++)for(let j=0;j<m;j++)if((hi>>i&1)&&(hi>>j&1))check(ge(K,W[i][j]),"high marginal cap");
   recurrence(u,K,z,"restricted_recurrences");
   for(let r=3;r<=m+1;r++)if(!t[r][0]){let a=sum(Array.from({length:r-1},(_,i)=>pow(K,i)));check(ge(mul(e,pow(a,2)),pow(u[1],2)),"clique-free floor");out.clique_free_bounds++}
   let K0=one;for(let row of W)for(let a of row)K0=max(K0,a);let w=cliques(full,true);check(eq(w[1],one)&&eq(w[2],one),"normalized weights");recurrence(w,K0,z,"weighted_recurrences",true);
 }
 let seed=1973;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 function table(m,M,values){let q=Array.from({length:m},()=>Array(m).fill(0));let k=0;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)q[i][j]=q[j][i]=values(k++,i,j);stats(q,M)}
 for(let code=0;code<729;code++)table(4,2,k=>Math.floor(code/3**k)%3);
 for(let m=3;m<=7;m++){table(m,1,()=>1);table(m,1,(_,i,j)=>(i%2)!==(j%2)?1:0);table(m,1,(_,i,j)=>Math.floor(i/3)===Math.floor(j/3)?1:0);for(let t=0;t<65;t++)table(m,4,()=>rnd(5))}
 function geometry(m){
   let N=1<<m,rows=Array.from({length:m},()=>[]),idx=Array.from({length:m},()=>Array(N));let k=0;for(let i=0;i<m;i++)for(let x=0;x<N;x++)if(!(x>>i&1)){let b=1n<<BigInt(k++);rows[i].push(b);idx[i][x]=idx[i][x^(1<<i)]=b}
   let squares=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let x=0;x<N;x++)if(!(x>>i&1)&&!(x>>j&1)){squares.push([i,j,idx[i][x]|idx[i][x^(1<<j)]|idx[j][x]|idx[j][x^(1<<i)]])}
   const valid=g=>squares.every(s=>(g&s[2])!==s[2]);
   function read(g){let rc=rows.map(a=>a.reduce((s,b)=>s+Number(!!(b&g)),0)),q=Array.from({length:m},()=>Array(m).fill(0));for(let [i,j,b] of squares)if(!(b&g)){q[i][j]++;q[j][i]++}return {rc,q,D:q.flat().reduce((a,b)=>a+b,0)}}
   const rowMasks=rows.map(a=>a.reduce((x,y)=>x|y,0n));let parity=0n;for(let i=0;i<m;i++)for(let x=0;x<N;x++)if(!(x>>i&1)){let p=0,y=x;while(y){p^=y&1;y>>=1}if(p)parity|=idx[i][x]}
   function graph(g){check(valid(g),"graph not square-free");out.actual_graphs++;let {rc,q,D}=read(g),M=1<<(m-2),ds=rc.map(x=>x-M),S=ds.reduce((a,b)=>a+b,0);if(S<=0||!D)return;out.actual_ratio_graphs++;
     let best=-Infinity;
     for(let keep=0;keep<(1<<m);keep++){let h=0n,u=0,V=0;for(let i=0;i<m;i++){h|=rowMasks[i]&((keep>>i&1)?g:parity);if(keep>>i&1){u+=ds[i];for(let j=0;j<m;j++)if(keep>>j&1)V+=q[i][j]}}check(valid(h),"replacement not square-free");let a=read(h);check(a.rc.reduce((x,y)=>x+y,0)-m*M===u&&a.D===V,"replacement price");best=Math.max(best,D*u-S*V);out.actual_replacements++}
     let e=R(4*best-S*D,S*D);check(ge(e,z),"negative price debt");if(ge(R(1,16),e))out.actual_small_gap++;stats(q,M,e);
   }
   if(m===3){for(let g=0n;g<(1n<<BigInt(k));g++)if(valid(g))graph(g)}else{
     let bits=rows.flat();for(let t=0;t<100;t++){let a=bits.slice();for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let g=0n;for(let b of a)if(valid(g|b))g|=b;graph(g)}
     if(m===5)graph(0xb6df79ef7a97e95cbff4n)
   }
 }
 for(let m=3;m<=5;m++)geometry(m);
 return out;
}
console.log(JSON.stringify(replay(),null,2));
