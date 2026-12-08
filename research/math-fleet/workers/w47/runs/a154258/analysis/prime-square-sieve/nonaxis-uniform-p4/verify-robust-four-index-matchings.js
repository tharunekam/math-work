"use strict";
function verify(){
 const out={scope:"Finite geometry, arbitrary-orientation collision counts and deterministic matching/deletion inequalities only; not an analytic or Lean verification.",geometry:{L_min:2,L_max:24,quadruples:0,lex_gap_checks:0},slices:{primes:0,cases:0,tuples:0,collision_pairs:"0"},hypergraphs:{masks:0,nonempty:0,matchings:0,deletion_checks:0,repeat_rounds:0}};
 function assert(x,msg){if(!x)throw new Error(msg)}
 const F=[0n,1n];for(let i=2;i<=13*24+2;i++)F.push(F[i-1]+F[i-2]);
 const vals=(a,b)=>Array.from({length:b-a+1},(_,k)=>k+a);
 for(let L=2;L<=24;L++){
  const ranges=[vals(L,2*L),vals(3*L,4*L),vals(10*L,11*L),vals(12*L,13*L)];
  assert(F[12*L-1]*F[12*L]>F[11*L]+F[4*L]**2n+F[2*L],"t gap");
  assert(F[10*L-1]>F[4*L]**2n+F[2*L],"s gap");
  assert(F[3*L-1]*F[3*L]>F[2*L],"j gap");
  out.geometry.lex_gap_checks+=3;
  const seen=new Set();
  for(const i of ranges[0])for(const j of ranges[1])for(const s of ranges[2])for(const t of ranges[3]){
   const D=F[t]**2n+F[s]-F[j]**2n-F[i];assert(D>0n,"positive");assert(!seen.has(D),"collision");seen.add(D);out.geometry.quadruples++;
  }
 }
 const primes=[];for(let p=11;p<=97;p++){let ok=true;for(let d=2;d*d<=p;d++)if(p%d===0){ok=false;break;}if(ok)primes.push(p);}
 out.slices.primes=primes.length;let collisionPairs=0n;
 for(const p of primes)for(const L of [3,5,8,13]){
  const R=[vals(L,2*L),vals(3*L,4*L),vals(10*L,11*L),vals(12*L,13*L)],b=BigInt(p),M=L+1;
  const A=R.map((r,k)=>r.map(i=>Number((k===1||k===3?F[i]**2n:F[i])%b)));
  for(let role=0;role<4;role++){
   const free=(role+1)%4,counts=new Map();
   for(const a of A[free])counts.set(a,(counts.get(a)||0)+1);
   const multiplicity=Math.max(...counts.values());
   for(let fixed=0;fixed<M;fixed++){
    const hist=new Array(p).fill(0);let n=0;
    for(let i=0;i<M;i++)for(let j=0;j<M;j++)for(let s=0;s<M;s++)for(let t=0;t<M;t++){
     const x=[i,j,s,t];if(x[role]!==fixed)continue;
     let d=(A[3][t]+A[2][s]-A[1][j]-A[0][i]+2*p)%p;
     const sign=((i*i+3*j+5*s+t*t+7*i*t+p)%11)<5?-1:1;
     d=(sign*d+p)%p;hist[d]++;n++;
    }
    assert(n===M**3,"slice size");
    const max=2*multiplicity*M*M;assert(Math.max(...hist)<=max,"signed slice fiber");
    const sum=hist.reduce((a,c)=>a+BigInt(c)*BigInt(c),0n);
    assert(sum<=BigInt(n)*BigInt(max),"collision bound");
    collisionPairs+=sum;out.slices.cases++;out.slices.tuples+=n;
   }
  }
 }
 out.slices.collision_pairs=String(collisionPairs);
 const E=Array.from({length:16},(_,e)=>({vertices:[0+(e&1),2+((e>>1)&1),4+((e>>2)&1),6+((e>>3)&1)],id:e}));
 for(const e of E)e.bits=e.vertices.reduce((a,v)=>a|(1<<v),0);
 function stats(es){let W=0,deg=Array(8).fill(0);for(const e of es){W+=e.w;for(const v of e.vertices)deg[v]+=e.w;}return {W,deg,D:deg.reduce((a,b)=>a+b*b,0)};}
 function matching(es){let used=0,sel=[];for(const e of es){if(!(used&e.bits)){used|=e.bits;sel.push(e);}}assert(es.every(e=>!!(used&e.bits))||es.length===0,"maximal");return sel;}
 for(let mask=0;mask<65536;mask++){
  out.hypergraphs.masks++;const es=E.filter(e=>(mask>>e.id)&1).map(e=>({...e,w:1+((e.id*7+(mask%17))%13)}));
  if(!es.length)continue;out.hypergraphs.nonempty++;
  const st=stats(es),sel=matching(es);
  assert(st.W*st.W<=4*sel.length*st.D,"matching bound");out.hypergraphs.matchings++;
  const sets=[0,255,mask&255,(mask>>8)&255];
  for(let v=0;v<8;v++){sets.push(1<<v);for(let u=v+1;u<8;u++)sets.push((1<<v)|(1<<u));}
  for(const S of sets){
   let k=0;for(let v=0;v<8;v++)if(S>>v&1)k++;
   const remain=es.filter(e=>!(e.bits&S));const removed=st.W-stats(remain).W;
   assert(removed*removed<=k*st.D,"vertex deletion bound");
   const cut=remain.filter(e=>e.id%3!==mask%3);
   const cst=stats(cut);
   assert(stats(remain).W-cst.W<=13*(remain.length-cut.length),"edge deletion bound");
   assert(cst.D<=st.D,"degree monotonicity");
   const cm=matching(cut);assert(cst.W*cst.W<=4*cm.length*st.D,"post-delete matching bound");
   out.hypergraphs.deletion_checks++;
  }
  let rem=es;let seen=0;
  while(rem.length){const m=matching(rem);assert(m.length>0,"nonempty match");let cut=0;for(const e of m){assert(!(seen>>e.id&1),"reused edge");cut|=1<<e.id;}seen|=cut;rem=rem.filter(e=>!(cut>>e.id&1));out.hypergraphs.repeat_rounds++;}
  assert(seen===mask,"partition");
 }
 return out;
}
console.log(JSON.stringify(verify(), null, 2));
