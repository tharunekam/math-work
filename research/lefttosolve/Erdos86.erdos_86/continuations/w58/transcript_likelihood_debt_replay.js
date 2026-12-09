"use strict";
function replay(){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a||1n};
 const R=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let d=gcd(a,b);return[a/d,b/d]};
 const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),ge=(a,b)=>a[0]*b[1]>=b[0]*a[1],eq=(a,b)=>ge(a,b)&&ge(b,a),max=(a,b)=>ge(a,b)?a:b,abs=a=>a[0]<0n?neg(a):a,sq=a=>mul(a,a),sum=a=>a.reduce(add,R(0));
 const z=R(0),one=R(1),half=R(1,2),quarter=R(1,4);
 const check=(b,m)=>{if(!b)throw Error(m)};
 const out={graphs:0,positive_ratio_graphs:0,trees:0,variable_depth_trees:0,leaves:0,local_embeddings:0,literal_gluings:0,full_root_mark_tests:0,free_root_mark_tests:0,averaged_covariance_tests:0,small_gap_trees:0,relative_concentration_tests:0};

 const newChecks={pointwise:0,leaf_additions:0,transcript_budgets:0,event_contractions:0,posterior_splits:0,posterior_variances:0,zero_support:0,synthetic_families:0,synthetic_small_gap:0,actual_families:0,actual_small_gap:0};
 const tri=x=>div(sq(sub(x,one)),add(x,one));
 function likelihood(L,theta,ar,removed,actual){
   const E=f=>sum(L.map(l=>mul(l.weight,f(l))));
   const eps=add(theta,mul(R(2),ar)),c=add(one,theta),alpha=l=>add(sub(c,mul(R(2),l.u)),l.w);
   check(eq(E(l=>l.all),one)&&eq(E(l=>l.w),sub(one,removed))&&eq(E(l=>l.u),sub(one,ar)),"normalized transcript data");
   check(ge(eps,z)&&ge(removed,z)&&ge(theta,z)&&eq(E(alpha),sub(eps,removed)),"normalized debt");
   for(const l of L){
     const t=div(one,add(one,l.w)),price=sub(mul(l.u,t),mul(l.w,sq(t)));
     check(ge(l.all,l.w)&&ge(l.w,z)&&ge(alpha(l),z)&&ge(div(c,R(4)),price),"scalar cap");
     check(ge(add(mul(theta,sub(l.w,one)),mul(R(2),alpha(l))),tri(l.w)),"triangular pointwise");
     check(ge(add(tri(l.w),sub(l.all,l.w)),tri(l.all)),"triangular addition");newChecks.pointwise++;newChecks.leaf_additions++;
   }
   const D=E(l=>tri(l.all)),q=E(l=>l.all[0]===0n?one:z);
   check(ge(mul(R(2),eps),add(D,mul(c,removed))),"joint triangular query budget");newChecks.transcript_budgets++;
   check(ge(mul(R(2),eps),mul(q,add(one,eps))),"zero posterior support");newChecks.zero_support++;
   check(ge(div(D,R(2)),sq(div(E(l=>abs(sub(l.all,one))),R(2)))),"TV Cauchy");
   const part=(a,b)=>a[0]===0n&&b[0]===0n?z:div(sq(sub(a,b)),add(a,b));
   for(let mask=0;mask<(1<<L.length);mask++){
     const S=L.filter((_,i)=>mask>>i&1),a=sum(S.map(l=>l.weight)),b=sum(S.map(l=>mul(l.weight,l.all)));
     check(ge(D,add(part(a,b),part(sub(one,a),sub(one,b)))),"event data processing");newChecks.event_contractions++;
   }
   const node=S=>{const P=sum(S.map(l=>l.weight)),Q=sum(S.map(l=>mul(l.weight,l.all)));return {m:div(add(P,Q),R(2)),z:div(sub(Q,P),add(P,Q))}};
   function increments(S,used=0){
     if(S.length===1)return z;
     let left,right;
     if(actual){
       const common=S.reduce((m,l)=>m&l.fixed,~used);
       check(!!common,"partition has common unqueried axis");
       const bit=common&-common;
       left=S.filter(l=>!(l.value&bit));right=S.filter(l=>!!(l.value&bit));
       if(!left.length||!right.length)return increments(S,used|bit);
       used|=bit;
     }else{left=S.slice(0,1);right=S.slice(1)}
     const p=node(S),a=node(left),b=node(right);
     check(eq(p.m,add(a.m,b.m))&&eq(mul(p.m,p.z),add(mul(a.m,a.z),mul(b.m,b.z))),"posterior martingale");newChecks.posterior_splits++;
     return sum([mul(a.m,sq(sub(a.z,p.z))),mul(b.m,sq(sub(b.z,p.z))),increments(left,used),increments(right,used)]);
   }
   const leafVariance=sum(L.map(l=>{const a=node([l]);return mul(a.m,sq(a.z))}));
   check(eq(leafVariance,div(D,R(2)))&&eq(leafVariance,increments(L))&&ge(eps,leafVariance),"exact posterior variance budget");newChecks.posterior_variances++;
   if(actual){newChecks.actual_families++;if(ge(R(1,16),eps))newChecks.actual_small_gap++}else{newChecks.synthetic_families++;if(ge(R(1,16),eps))newChecks.synthetic_small_gap++}
 }
 function scalarCap(u,w){
   if(ge(z,u))return z;
   if(!w[0]||ge(u,mul(R(2),w)))return sub(u,w);
   return div(sq(u),mul(R(4),w));
 }
 function synthetic(){
   likelihood([{weight:one,u:one,w:one,all:one}],z,z,z,false);
   for(let den=2;den<=12;den++)for(let a=1;a<den;a++){
     let p=R(a,den),q=sub(one,p);
     for(let j=0;j<=4;j++){
       const all0=R(j,2),all1=div(sub(one,mul(p,all0)),q);
       if(!ge(all1,z))continue;
       for(let h=0;h<=4;h++){
         const u0=R(h,2),u1=div(sub(one,mul(p,u0)),q);
         for(const factor of [one,R(3,4),half]){
           let L=[{weight:p,u:u0,w:mul(all0,factor),all:all0},{weight:q,u:u1,w:mul(all1,factor),all:all1}];
           let B=L.reduce((b,l)=>max(b,scalarCap(l.u,l.w)),quarter);
           likelihood(L,sub(mul(R(4),B),one),z,sub(one,factor),false);
         }
       }
     }
   }
   // Rare-event controls: vacancy-biased probability 1/k, ordinary probability 2^(-k^2).
   for(let k=4;k<=32;k++){
     const p=R(1n,1n<<BigInt(k*k)),q=R(1,k),w0=div(q,p),w1=div(sub(one,q),sub(one,p)),u1=div(one,sub(one,p));
     const L=[{weight:p,u:z,w:w0,all:w0},{weight:sub(one,p),u:u1,w:w1,all:w1}];
     likelihood(L,sub(mul(R(4),scalarCap(u1,w1)),one),z,z,false);
   }
 }

 let seed=19318517;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 function geometry(n){
   const N=1<<n,all=N-1,axes=Array.from({length:n},(_,i)=>i),xs=Array.from({length:N},(_,i)=>i),idx=axes.map(()=>Array(N)),sb=axes.map(()=>axes.map(()=>Array(N).fill(0n))),bits=[],faces=[];
   let k=0,parity=0n;
   for(let i of axes)for(let x of xs)if(!(x>>i&1)){let b=1n<<BigInt(k++);bits.push(b);idx[i][x]=idx[i][x^(1<<i)]=b;let y=x,t=0;while(y){t^=y&1;y>>=1}if(t)parity|=b}
   for(let i of axes)for(let j of axes)if(i<j)for(let x of xs)if(!(x>>i&1)&&!(x>>j&1)){let b=idx[i][x]|idx[i][x^(1<<j)]|idx[j][x]|idx[j][x^(1<<i)];faces.push(b);for(let y of [x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)])sb[i][j][y]=sb[j][i][y]=b}
   const valid=g=>faces.every(b=>(g&b)!==b);
   function stats(g){let e=bits.reduce((s,b)=>s+Number(!!(g&b)),0),v=faces.reduce((s,b)=>s+Number(!(g&b)),0);return [sub(R(e,bits.length),half),R(v,faces.length)]}
   const mk=(fixed,value)=>({fixed,value,free:all^fixed,vertices:xs.filter(x=>(x&fixed)===value)});
   function graph(g){
     check(valid(g),"input square-free");out.graphs++;const [delta,v]=stats(g);if(delta[0]<=0n||v[0]<=0n)return;out.positive_ratio_graphs++;const lambda=div(delta,v);
     function data(L){
       let {fixed,value,free,vertices}=L,weight=R(vertices.length,N);
       let a=axes.map(i=>R(2*vertices.reduce((s,x)=>s+Number(!!(g&idx[i][x])),0)-vertices.length,2*n*vertices.length));
       let q=axes.map(i=>axes.map(j=>R(i===j?0:vertices.reduce((s,x)=>s+Number(!(g&sb[i][j][x])),0),n*(n-1)*vertices.length)));
       let Uall=sum(a),Vall=sum(q.flat()),U=sum(a.filter((_,i)=>free>>i&1)),V=sum(q.flatMap((row,i)=>row.filter((_,j)=>(free>>i&1)&&(free>>j&1))));
       let A=sub(mul(half,U),mul(quarter,mul(lambda,V)));
       const keepStats=keep=>[sum(a.filter((_,i)=>keep>>i&1)),sum(q.flatMap((row,i)=>row.filter((_,j)=>(keep>>i&1)&&(keep>>j&1))))];
       let M=null,best=0,opts=[];
       for(let keep=0;keep<N;keep++)if(!(keep&fixed)){
         let h=0n;for(let i of axes)for(let x of xs)if(!(x>>i&1)){let b=idx[i][x];let present=(keep>>i&1)?!!(g&idx[i][(x&free)|value]):!!(parity&b);if(present)h|=b}
         let [u,vv]=keepStats(keep),[hu,hv]=stats(h);
         check(valid(h)&&eq(hu,u)&&eq(hv,vv),"literal lifted leaf");out.local_embeddings++;
         let price=sub(u,mul(lambda,vv));opts.push(keep);if(M===null||ge(price,M)){M=price;best=keep}
       }
       check(ge(M,A),"leaf half retention cap");
       let l1=sum(axes.filter(i=>free>>i&1).map(i=>abs(sub(a[i],mul(lambda,sum(q[i].filter((_,j)=>free>>j&1)))))));
       return {...L,weight,a,q,Uall,Vall,U,V,A,M,best,opts,keepStats,l1};
     }
     const root=data(mk(0,0));check(eq(root.Uall,delta)&&eq(root.Vall,v),"literal root averages");
     const trees=[[mk(0,0)]];
     for(let i of axes)trees.push([mk(1<<i,0),mk(1<<i,1<<i)]);
     for(let t=0;t<7;t++){
       let leaves=[];
       function split(fixed,value){let avail=axes.filter(i=>!(fixed>>i&1));if(avail.length<=2||(fixed!==0&&rnd(3)===0)){leaves.push(mk(fixed,value));return}let i=avail[rnd(avail.length)],f=fixed|(1<<i);split(f,value);split(f,value|(1<<i))}
       split(0,0);trees.push(leaves);
     }
     for(let T of trees){
       let L=T.length===1?[root]:T.map(data);out.trees++;out.leaves+=L.length;if(new Set(L.map(l=>l.vertices.length)).size>1)out.variable_depth_trees++;
       const E=f=>sum(L.map(l=>mul(l.weight,f(l))));
       let B=L.reduce((b,l)=>max(b,l.M),root.M),D=sub(B,mul(quarter,delta)),theta=div(mul(R(4),D),delta);
       let kbar=E(l=>R(axes.filter(i=>l.fixed>>i&1).length)),ar=sub(delta,E(l=>l.U)),vr=sub(v,E(l=>l.V)),eps=add(theta,div(kbar,mul(R(n),delta)));
       check(eq(E(l=>l.Uall),delta)&&eq(E(l=>l.Vall),v),"partition original averages");
       check(ge(div(kbar,R(2*n)),abs(ar))&&ge(vr,z),"removed flags bounds");
       const debt=E(l=>sub(B,l.A));
       check(eq(debt,sub(add(D,mul(half,ar)),mul(quarter,mul(lambda,vr))))&&ge(debt,z),"exact stopped debt");
       check(ge(eps,add(div(mul(R(4),debt),delta),div(vr,v))),"joint budget");
       likelihood(L.map(l=>({weight:l.weight,u:div(l.U,delta),w:div(l.V,v),all:div(l.Vall,v),fixed:l.fixed,value:l.value})),theta,div(ar,delta),div(vr,v),true);
       for(let t=0;t<5;t++){
         let ks=L.map(l=>t===0?0:t===1?l.free:t===2?l.best:l.opts[rnd(l.opts.length)]),h=0n;
         for(let i of axes)for(let x of xs)if(!(x>>i&1)){let j=L.findIndex(l=>(x&l.fixed)===l.value),l=L[j],b=idx[i][x];let present=(ks[j]>>i&1)?!!(g&b):!!(parity&b);if(present)h|=b}
         let [u0,v0]=stats(h),u=E(l=>l.keepStats(ks[L.indexOf(l)])[0]),vv=E(l=>l.keepStats(ks[L.indexOf(l)])[1]);
         check(valid(h)&&eq(u0,u)&&eq(v0,vv)&&ge(B,sub(u,mul(lambda,vv))),"literal adaptive gluing");out.literal_gluings++;
       }
       let fullWorst=[],freeWorst=[];
       for(let l of L){
         let d=sub(B,l.A),F=z,G=z;
         for(let mark=0;mark<N;mark++){
           function negCov(freeOnly){
             let Q=freeOnly?l.V:l.Vall;if(!Q[0])return z;
             let q=l.q,allowed=i=>!freeOnly||(l.free>>i&1);
             let a=sum(axes.filter(i=>allowed(i)&&(mark>>i&1)).flatMap(i=>axes.filter(allowed).map(j=>q[i][j])));
             let b=sum(axes.filter(i=>allowed(i)&&(mark>>i&1)).flatMap(i=>axes.filter(j=>allowed(j)&&(mark>>j&1)).map(j=>q[i][j])));
             return max(z,sub(div(sq(a),Q),b));
           }
           let f=negCov(true),g0=negCov(false);
           check(ge(div(mul(R(4),d),lambda),f),"free marginal covariance");out.free_root_mark_tests++;
           check(ge(add(f,mul(quarter,sub(l.Vall,l.V))),g0),"full mixture covariance");out.full_root_mark_tests++;
           F=max(F,f);G=max(G,g0);
         }
         fullWorst.push(G);freeWorst.push(F);
       }
       check(ge(mul(v,eps),E(l=>fullWorst[L.indexOf(l)])),"full covariance aggregate");
       check(ge(div(mul(R(4),debt),lambda),E(l=>freeWorst[L.indexOf(l)])),"free covariance aggregate");out.averaged_covariance_tests+=2;
       if(ge(one,eps)){
         out.small_gap_trees++;
         const M=E(l=>l.l1);check(ge(mul(sq(delta),eps),sq(M)),"relative row alignment");
         let a=max(z,sub(div(E(l=>abs(sub(l.Uall,delta))),delta),mul(R(2),eps))),b=max(z,sub(div(E(l=>abs(sub(l.Vall,v))),v),mul(R(2),eps)));
         check(ge(eps,sq(a))&&ge(mul(R(4),eps),sq(b)),"relative transcript concentration");out.relative_concentration_tests+=3;
       }
     }
   }
   if(n===3){for(let g=0n;g<(1n<<BigInt(k));g++)if(valid(g))graph(g)}else{
     for(let t=0;t<75;t++){let a=bits.slice();for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}let g=0n;for(let b of a)if(valid(g|b))g|=b;graph(g)}
     if(n===5)graph(0xb6df79ef7a97e95cbff4n)
   }
 }
 for(let n=3;n<=5;n++)geometry(n);
 synthetic();
 return {previous_regression:out,likelihood:newChecks};
}
console.log(JSON.stringify(replay(),null,2));
