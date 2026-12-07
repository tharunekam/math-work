function replay() {
  function gcd(a,b) {return b ? gcd(b,a%b) : (a<0n ? -a : a);}
  function q(a,b=1n) {a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g];}
  const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]), div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
  const neg=a=>q(-a[0],a[1]), sub=(a,b)=>add(a,neg(b)),sq=a=>mul(a,a);
  const sum=(...a)=>a.reduce(add,q(0)),prod=(...a)=>a.reduce(mul,q(1));
  const cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0;
  const min=(a,b)=>cmp(a,b)<0?a:b,max=(a,b)=>cmp(a,b)>0?a:b;
  const positive=a=>max(a,q(0)),abs=a=>max(a,neg(a)),out=a=>a.join('/');

  const N=5,zero=q(0),one=q(1),half=q(1,2);
  const S=(...a)=>Array.from({length:N+1},(_,i)=>a[i]||zero), cn=x=>S(x),
    A=(x,y)=>x.map((v,i)=>add(v,y[i])), Z=(x,y)=>x.map((v,i)=>sub(v,y[i])),
    M=(x,y)=>x.map((_,i)=>sum(...x.slice(0,i+1).map((v,j)=>mul(v,y[i-j])))),
    P=(...xs)=>xs.reduce(M,cn(one)), D=(x,y)=>{const r=S();for(let i=0;i<=N;i++)r[i]=div(sub(x[i],sum(...r.slice(0,i).map((v,j)=>mul(v,y[i-j])))),y[0]);return r;};
  const T=S(zero,one),assert=(a,s)=>{if(!a)throw Error(s)},eq=(a,b,msg)=>assert(!cmp(a,b),msg);
  function evaluate(qv,k1){
    const p0=div(one,mul(q(5),qv)),G=sub(q(4,5),qv),r=mul(q(2),G),k0=div(sub(q(-1,5),mul(sub(one,mul(q(2),p0)),r)),qv);
    const k=S(k0,k1),g=sub(half,p0);
    function quantities(b){
      const p=A(cn(p0),M(k,b)),a=Z(cn(one),b),b2=M(b,b),t=P(b,p,p,cn(q(1,5)));
      const tri=A(A(P(t,a,a),P(cn(half),a,b2,p,p)),P(cn(q(1,6)),b2,b));
      const x=D(Z(cn(q(-1,5)),M(cn(qv),k)),M(cn(q(2)),Z(cn(half),p)));
      const beta=Z(A(cn(sub(div(qv,q(5)),q(2,25))),M(cn(div(G,q(5))),b)),
        M(b2,A(cn(q(2,25)),P(x,x,Z(cn(half),p)))));
      return {tri,beta,x,p};}
    let b=S();
    for(let i=0;i<N;i++){const d=Z(T,quantities(b).tri);b=A(b,M(cn(div(q(5),sq(p0))),d));}
    const v=quantities(b);v.tri.forEach((u,i)=>eq(u,T[i],'inverse physical triangle series'));eq(v.x[0],r,'interior stationary capture');
    const K=prod(q(25),sq(qv),G),C=mul(sq(mul(q(125),sq(qv))),sum(q(-2,25),mul(q(3,10),G),prod(q(2),sub(one,mul(q(2),p0)),sq(G))));
    eq(v.beta[1],K,'linear profile');eq(v.beta[2],C,'quadratic profile');
    return {v,b,k0,p0,qv,K,C};}
  const data=[];
  for(const qv of [q(6249,12500),half,q(6251,12500)]){
    const A0=evaluate(qv,zero),A1=evaluate(qv,one),Am=evaluate(qv,q(-1));
    const H=A0.v.beta[4],L=div(sub(A1.v.beta[4],Am.v.beta[4]),q(2)),Q=sub(div(add(A1.v.beta[4],Am.v.beta[4]),q(2)),H);
    assert(cmp(Q,zero)<0,'strict optimizing quadratic');
    const best=div(neg(L),mul(q(2),Q)),quartic=add(H,mul(div(L,q(2)),best)),v=evaluate(qv,best);
    eq(v.v.beta[4],quartic,'optimized quartic');
    for(const k1 of [q(-8),q(-1,3),q(22,7),q(21)]){const z=evaluate(qv,k1);eq(z.v.beta[3],v.v.beta[3],'cubic stationary');eq(z.v.beta[4],sum(H,mul(L,k1),mul(Q,sq(k1))),'all physical quartic terms');}
    if(!cmp(qv,half))eq(v.v.beta[3],q(6209375,1024),'half cubic');
    data.push({mass:out(qv),cross_slope_at_zero:out(A0.k0),slope_derivative_in_triangle_mass:out(best),triangle_series_minimum_cost:v.v.beta.slice(0,5).map(out),
      optimal_exceptional_mass_series:v.b.slice(0,4).map(out),optimal_cross_density_series:v.v.p.slice(0,3).map(out),optimal_capture_fraction_series:v.v.x.slice(0,2).map(out)});}
  // Eight doubled equations, 20*mass drift in the diagonal and 2*5*mass drift in the pivot.
  const inversePerturbation=prod(q(38,5),q(30),q(1,12500));assert(cmp(inversePerturbation,one)<0,'uniform inverse remains nonsingular');
  return {uniform_neumann_norm_bound:out(inversePerturbation),parameterization:'p=p0+k(T)b; T=b(1-b)^2p^2/5 +(1-b)b^2p^2/2+b^3/6',exact_analytic_model:data};
}
console.log(JSON.stringify(replay(),null,2));
