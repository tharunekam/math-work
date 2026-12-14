// Exact integer-scaled audit; run with node opposed_reflections_audit.js.
// Synthetic paths and complete quadratic factor multisets are not graph spectra.
function run(){
 const L=12, C={path_components:0,signed_checks:0,general_checks:0,strict_signed:0,
    synthetic_multisets:0,mixed_multisets:0,actual_graphs:0,irregular_graphs:0,
    graph_fourth_ledgers:0,graph_integer_selections:0,star_union_graphs:0,
    star_signed_moment_checks:0,algebraic_controls:0};
 function assert(x,msg){if(!x)throw Error(msg)}
 function verify(xs,h){
   const n=xs.length;if(!n)return;
   const adj=xs.map(()=>[]), map=new Map();
   xs.forEach((x,i)=>{assert(Math.abs(x)>2*L,"retained range");if(!map.has(x))map.set(x,[]);map.get(x).push(i)});
   for(const [color,shift] of [[0,-L],[1,L]]){
     for(const [x,a] of map){const y=shift-x;if(x>=y||!map.has(y))continue;
       const b=map.get(y);
       for(let j=0;j<Math.min(a.length,b.length);j++){
         adj[a[j]].push([b[j],color]);adj[b[j]].push([a[j],color]);
       }
     }
   }
   let seen=new Set(), wholeE=0,wholeZ=0,wholeS=[0,0];
   for(let i=0;i<n;i++){
     if(seen.has(i))continue;
     let stack=[i],vs=[];seen.add(i);
     while(stack.length){let v=stack.pop();vs.push(v);for(let [w] of adj[v])if(!seen.has(w)){seen.add(w);stack.push(w)}}
     const k=vs.length, a=vs.map(v=>Math.abs(xs[v])).sort((a,b)=>a-b);
     let S=[0,0],edges=0, E=0,Z=0,sum=0;
     for(let v of vs){let x=xs[v],b=Math.abs(x)-h;E+=4*b*b;Z+=Math.sign(x)*b;sum+=b;
       edges+=adj[v].length;
       for(let c=0;c<2;c++)if(!adj[v].some(w=>w[1]===c))S[c]++;}
     assert(edges===2*(k-1)&&S[0]+S[1]===2,"path");
     for(let j=1;j<k;j++)assert(a[j]-a[j-1]===L,"unit spacing");
     assert(3*k*E===k*k*(k*k-1)*L*L+12*sum*sum,"exact centering");
     const B=E-(6*k-10)*L*L, z=(S[0]-S[1])*L/2-Z;
     assert(B>=0,"central support");
     if(k%2===0)assert(Math.abs(z)===(k/2-1)*L,"even signed debit");
     else assert(Math.abs(z*k)===Math.abs(sum),"odd signed debit");
     for(let t=0;t<=12;t++)for(let sg of [-1,1]){
       const gap=4*B-2*t*sg*z*L+t*t*k;
       assert(gap>=0,"signed tilted support");C.signed_checks++;
       if(gap>0)C.strict_signed++;
     }
     for(let m=1;m<=20;m++){
       assert(3*E>=(3*m*(m+1)*k-m*(m+1)*(2*m+1))*L*L,"all-m support");C.general_checks++;
     }
     wholeE+=E;wholeZ+=Z;wholeS[0]+=S[0];wholeS[1]+=S[1];C.path_components++;
   }
   for(let t=0;t<=12;t++){
     let z=(wholeS[0]-wholeS[1])*L/2-wholeZ;
     assert(4*(wholeE-(6*n-5*(wholeS[0]+wholeS[1]))*L*L)>=2*t*z*L-t*t*n,"summed signed support");
   }
 }
 function path(n,a,sg){return Array.from({length:n},(_,i)=>(a+i*L)*(i%2?-sg:sg))}
 for(let n=1;n<=32;n++)for(let shift=0;shift<12;shift++)for(let sg of [-1,1])for(let off of [-35,-13,-6,0,5,12,31]){
   let a=36+shift, h=a+(n-1)*L/2+off;
   if(h<=0)continue;
   verify(path(n,a,sg),h);C.synthetic_multisets++;
 }
 let seed=552;
 function rand(k){seed=(1664525*seed+1013904223)>>>0;return seed%k}
 for(let k=0;k<4000;k++){
   let xs=[];for(let i=0;i<1+rand(8);i++)xs.push(...path(1+rand(16),36+rand(25),rand(2)?1:-1));
   verify(xs,36+rand(180));C.mixed_multisets++;
 }
 function matmul(A,B){let n=A.length;return A.map((row,i)=>row.map((_,j)=>row.reduce((s,x,k)=>s+x*B[k][j],0)))}
 function tr(A){return A.reduce((s,r,i)=>s+r[i],0)}
 for(let n=2;n<=6;n++){
   let edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
   for(let mask=0;mask<2**edges.length;mask++){
     let A=Array.from({length:n},()=>Array(n).fill(0));
     edges.forEach(([i,j],k)=>{if((mask>>k)&1)A[i][j]=A[j][i]=1});
     let g=A.map(r=>r.reduce((s,x)=>s+x,0));if(Math.min(...g)===0)continue;
     let A2=matmul(A,A), ok=true;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(A2[i][j]>1)ok=false;
     if(!ok)continue;
     C.actual_graphs++;if(Math.min(...g)!==Math.max(...g))C.irregular_graphs++;
     let A4=matmul(A2,A2);assert(tr(A4)===g.reduce((s,x)=>s+2*x*x-x,0),"fourth trace");C.graph_fourth_ledgers++;
     let P=A,p=[0,tr(A)];for(let k=2;k<=n;k++){P=matmul(P,A);p.push(tr(P))}
     let c=[1];for(let k=1;k<=n;k++){let z=-p.slice(1,k+1).reduce((s,x,i)=>s+x*c[k-i-1],0);assert(z%k===0,"Newton integer");c.push(z/k)}
     let roots=[];
     for(let x=-(n-1);x<=n-1;x++){
       while(c.length>1){let b=[c[0]];for(let j=1;j<c.length;j++)b.push(c[j]+x*b[j-1]);
         if(b.pop()!==0)break;c=b;roots.push(x)}
     }
     let xs=roots.filter(x=>Math.abs(x)>2).map(x=>L*x);
     if(xs.length){verify(xs,L*Math.max(1,Math.min(...g)));C.graph_integer_selections++}
   }
 }
 // Disjoint unions of stars K_{1,k^2}, genuine simple C4-free graphs.
 // The complete nonzero spectrum is the signed list +/-k, with zero roots omitted.
 for(let k=0;k<600;k++){
   let values=Array.from({length:1+rand(12)},()=>3+rand(10)), xs=values.flatMap(a=>[-L*a,L*a]);
   const N=values.reduce((s,a)=>s+1+a*a,0), zeros=N-2*values.length;
   assert(zeros>=0,"zero multiplicity");
   const h=3+rand(8),d=h*h;
   verify(xs,h*L);C.star_union_graphs++;
   let roots=values.flatMap(a=>[-a,a]);roots.splice(roots.indexOf(Math.max(...values)),1);
   let lhs=0,rhs=0;for(let mu of roots){let b=Math.abs(mu)-h;
     lhs+=mu**3-d*mu;rhs+=Math.sign(mu)*(2*d*b+3*h*b*b+b**3)}
   assert(lhs===rhs,"exact signed moment");C.star_signed_moment_checks++;
 }
 // Complete factor families, d=k^2+1. Monic x^2+t*x+b.
 for(let k=2;k<=1001;k++){
   const d=BigInt(k*k+1), K=BigInt(k), F=[[1n,-d,7n],[-1n,-d,7n],[0n,-d,2n],[2n,1n-d,2n],[-2n,1n-d,2n]];
   let raw=0n,trace=0n;
   for(let [t,b,a] of F){let disc=t*t-4n*b;assert(4n*K*K<disc&&disc<(2n*K+1n)**2n,"irreducible discriminant");
     let p2=t*t-2n*b,p4=t**4n-4n*t*t*b+2n*b*b;raw+=a*(2n*d*d-2n*d*p2+p4);trace-=a*t}
   assert(raw===60n*d+22n&&trace===0n,"algebraic energy and trace");
   for(let shift of [-1n,1n]){
     let match=0n;for(let [t,b,a] of F){let p=-2n*shift-t,q=shift*shift+t*shift+b;
       let other=F.find(([t,b])=>t===p&&b===q);if(other)match+=2n*(a<other[2]?a:other[2])}
     assert(match===22n,"algebraic reflected multiplicities");
   }
   C.algebraic_controls++;
 }
 return C;
}

console.log(JSON.stringify(run(),null,2));
