/* Exact catalogue and independent inverse reconstruction. */
function verifyFootprintCatalogue(){
 const F=Array.from({length:9},(_,i)=>i), T=[4,5,6,2], J=[1,3], D=[0,1,2], mod=a=>(a%3+3)%3;
 const xy=a=>[Math.floor(a/3),a%3], en=(a,b)=>3*mod(a)+mod(b), plus=(a,b)=>en(Math.floor(a/3)+Math.floor(b/3),a%3+b%3), neg=a=>en(-Math.floor(a/3),-(a%3)), sub=(a,b)=>plus(a,neg(b)), sm=(a,b)=>en(Math.floor(a/3)*b,(a%3)*b);
 const mul=(a,b)=>{const [x,y]=xy(a),[u,v]=xy(b);return en(x*u-y*v,x*v+y*u)};
 const inv=a=>F.find(b=>mul(a,b)===3), sq=a=>mul(a,a), div=(a,b)=>mul(a,inv(b)), vals=(a,b)=>[a,b,plus(a,b),sub(a,b)], sorted=a=>[...a].sort((x,y)=>x-y), key=a=>a.map(x=>x.join("")).join("/"), inc=(m,k)=>m.set(k,(m.get(k)||0)+1);
 const hist=m=>{const h={};for(const n of m.values())h[n]=(h[n]||0)+1;return h};
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const same=(a,b)=>a.size===b.size&&[...a].every(k=>b.has(k));
 const coset=(a,z)=>Math.min(...D.map(j=>plus(a,sm(z,j)))), quotient=z=>[...new Set(F.map(x=>coset(x,z)))];
 let rows=[];
 for(const z of [1,3,4,5]){
  const M=new Map(),by=[new Set(),new Set(),new Set(),new Set(),new Set()];
  for(const u0 of quotient(z))for(const u1 of quotient(z))for(const h0 of F)for(const h1 of F){
   const U=vals(u0,u1),H=vals(h0,h1),A=T.map((t,i)=>sorted(D.map(j=>plus(H[i],div(sq(plus(U[i],sm(z,j))),t)))));
   const rep=A.map((a,i)=>new Set(a).size<3?i:-1).filter(i=>i>=0);
   assert(rep.length===1||rep.length===4,"repeat domain");const k=key(A);by[rep.length===4?4:rep[0]].add(k);inc(M,k);
  }
  assert(M.size===405&&JSON.stringify(hist(M))==='{"1":81,"2":324}'&&by.every(a=>a.size===81),"r0 catalogue");
  // Independent reconstruction from every pair of chart-0/1 footprint triples.
  // Recover all possible local linear and quadratic coefficients from their multiset,
  // then require both underlying h and u maps to be linear.
  const local=T.map(t=>{
   const m=new Map(),C=div(sq(z),t);
   for(const A of F)for(const B of F){
    const a=sorted(D.map(j=>plus(plus(A,sm(B,j)),sm(C,j*j)))), k=a.join("");
    const u=div(mul(t,B),sm(z,2)),h=sub(A,div(sq(u),t));
    if(!m.has(k))m.set(k,[]);m.get(k).push([h,u]);
   }
   assert(m.size===18,"18 possible local triples");return m;
  });
  const re=new Set();
  for(const [a,A] of local[0])for(const [b,B] of local[1])for(const [h,u] of A)for(const [k,v] of B){
   const H=vals(h,k),U=vals(u,v);
   const C=T.map((t,i)=>sorted(D.map(j=>plus(H[i],div(sq(plus(U[i],sm(z,j))),t)))));
   assert(C[0].join("")===a&&C[1].join("")===b,"reconstruction");re.add(key(C));
  }
  assert(same(re,new Set(M.keys())),"r0 independent replay mismatch");
  rows.push({kind:"r-zero",z,orbits:729,footprints:M.size,multiplicity:hist(M),repeatChartSizes:by.map(a=>a.size),reconstructed:re.size});
 }
 const alpha=sub(inv(T[2]),inv(T[1])), beta=plus(inv(T[3]),inv(T[1]));
 assert(alpha===1&&beta===6,"residual coefficients");
 for(const q of J){
  const M=new Map(),re=new Set(),project=a=>coset(a,q),Q=quotient(q);
  for(const h0 of Q)for(const h1 of Q)for(const v of F){
   const H=vals(h0,h1),U=[0,v,v,neg(v)],A=T.map((t,i)=>sorted(D.map(j=>plus(plus(H[i],div(sq(U[i]),t)),sm(q,j)))));inc(M,key(A));
  }
  for(const c0 of Q)for(const c1 of Q)for(const s of [...new Set(F.map(sq))]){
   const C=[c0,c1,project(plus(plus(c0,c1),mul(alpha,s))),project(plus(sub(c0,c1),mul(beta,s)))];
   re.add(key(C.map(c=>sorted(D.map(j=>plus(c,sm(q,j)))))));
  }
  assert(same(re,new Set(M.keys()))&&M.size===45&&JSON.stringify(hist(M))==='{"1":9,"2":36}',"J replay");
  const residual=F.map(s=>[project(mul(alpha,s)),project(mul(beta,s))].join(""));assert(new Set(residual).size===9,"J residual injectivity");
  rows.push({kind:"through-J",q,orbits:81,footprints:M.size,multiplicity:hist(M),reconstructed:re.size});
 }
 // A through-outside-J host has fixed q=(D,1,0,0); its slope D is fixed.
 // Count intercept arrays, which determine the full exterior footprint for any such slope.
 const O=new Map(),R=new Set();
 for(const h0 of F)for(const h1 of F)for(const v of F){
  const H=vals(h0,h1),U=[0,v,v,neg(v)],A=T.map((t,i)=>[plus(H[i],div(sq(U[i]),t))]);inc(O,key(A));
 }
 for(const c0 of F)for(const c1 of F)for(const s of [...new Set(F.map(sq))])R.add(key([c0,c1,plus(plus(c0,c1),mul(alpha,s)),plus(sub(c0,c1),mul(beta,s))].map(x=>[x])));
 assert(same(R,new Set(O.keys()))&&O.size===405&&JSON.stringify(hist(O))==='{"1":81,"2":324}',"outside-J replay");
 rows.push({kind:"through-outside-J",orbits:729,footprints:405,multiplicity:hist(O),reconstructed:R.size});
 // Normalize r(p)=1 and h(p)=0. Every chart label is indexed by its distinct r=d.
 for(const z of F.slice(1)){
  const M=new Set();
  for(const h0 of F)for(const h1 of F)for(const u0 of F)for(const u1 of F){
   const H=vals(h0,h1),U=vals(u0,u1),A=T.map((t,i)=>D.map(d=>plus(H[i],div(sq(plus(U[i],sm(z,d))),t))));
   const h=[],u=[];
   for(let i=0;i<4;i++){
    const C=div(sq(z),T[i]),B=sm(sub(A[i][1],A[i][2]),2);
    u.push(div(mul(T[i],B),sm(z,2)));h.push(sub(A[i][0],div(sq(u[i]),T[i])));
    assert(A[i][1]===plus(plus(A[i][0],B),C)&&A[i][2]===plus(plus(A[i][0],neg(B)),C),"quadratic fit");
   }
   assert(h.join("")===H.join("")&&u.join("")===U.join(""),"nonzero-r unique inverse");M.add(key(A));
  }
  assert(M.size===6561,"nonzero r catalogue");rows.push({kind:"r-nonzero",z,orbits:6561,footprints:6561});
 }
 return {alpha,beta,rows};
}
console.log(JSON.stringify(verifyFootprintCatalogue()));
