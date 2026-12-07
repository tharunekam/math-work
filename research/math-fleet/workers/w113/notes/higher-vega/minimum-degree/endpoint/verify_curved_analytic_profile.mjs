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

  const d0=q(2,5),bscale=q(125,4),L=q(1,50),K=q(15,8);
  const low=xs=>xs.map(out);
  function lower(l,e){
    const tau=min(q(1,25),min(e,div(sub(sub(e,l),q(3,5)),q(2)))),k0=neg(add(q(3,5),tau)),h=sub(q(1,20),mul(q(5,4),tau));
    const net=sum(l,q(3,5),tau),both=cmp(net,zero)>0,mode=both?2:1;
    assert(cmp(tau,zero)>0&&cmp(tau,q(1,25))<0&&cmp(net,zero)!==0,'strict type');
    const B0=P(cn(bscale),T),allowed=P(cn(e),B0,B0),floor=A(cn(d0),P(cn(l),B0,B0)),b=S(),k=cn(k0);
    function calc(){
      const p=A(cn(d0),M(k,b)),a=Z(cn(one),b),dU=A(M(cn(d0),a),M(b,p)),dB=A(M(a,p),b),
        Tm=A(A(P(b,a,a,p,p,cn(q(1,5))),P(cn(half),a,b,b,p,p)),P(cn(q(1,6)),b,b,b)),
        price=both?Z(Z(floor,A(M(a,dU),M(b,dB))),allowed):Z(M(b,Z(floor,dB)),allowed);
      const x=D(Z(cn(q(-1,5)),M(cn(half),k)),M(cn(q(2)),Z(cn(half),p))),
        Bm=Z(A(cn(L),M(cn(q(3,50)),b)),M(M(b,b),A(cn(q(2,25)),P(x,x,Z(cn(half),p)))));
      return {price,Tm,Bm,x,p};}
    function inverse(){for(let n=1;n<=N;n++){const err=sub(T[n],calc().Tm[n]);b[n]=add(b[n],mul(bscale,err));}}
    for(let j=1;j<=N-2;j++){inverse();const err=calc().price[j+2];k[j]=add(k[j],div(err,mul(q(mode),sq(bscale))));}
    inverse();const res=calc();res.Tm.forEach((v,j)=>eq(v,T[j],'actual triangle'));res.price.forEach(v=>eq(v,zero,'vanishing true budget series'));
    eq(res.x[0],add(half,mul(q(5,2),tau)),'stationary mark fraction');eq(res.Bm[1],K,'linear');const H=sub(add(q(9,200),div(tau,q(20))),mul(q(5,8),sq(tau)));
    eq(res.Bm[2],mul(sq(bscale),H),'independent quadratic envelope');const gamma=div(h,q(mode));
    const wedge=both?sub(q(3,40),mul(q(2),gamma)):q(3,40),clique=sum(sq(res.x[0]),q(-3,10),mul(q(2),gamma));
    assert(cmp(wedge,zero)>0&&cmp(clique,zero)>0,'strict model comparison margins');
    return {lambda:out(l),e:out(e),t:out(tau),active_original_degree_classes:both?'B and U':'B alone',leading_price:out(gamma),unmarked_margin:out(wedge),clique_margin:out(clique),
      beta_coefficients:low(res.Bm.slice(0,5)),T_series_of_k:low(k.slice(0,3)),T_series_of_b:low(b.slice(0,4))};}
  const examples=[[-1,1,1,100],[-3,4,1,40],[-3,5,1,25],[-1,2,13,100],[0,1,13,20],[0,1,16,25],[1,4,22,25]].map(([n,d,j,k])=>lower(q(n,d),q(j,k)));
  const edgeNorm=[q(6249,12500),half,q(6251,12500)].map(qv=>{const p0=div(one,mul(q(5),qv));const delta=sub(div(q(4,5),p0),one);
    assert(cmp(delta,q(99,100))>0,'observable edge variation');return {q:out(qv),coefficient_per_b_squared:out(delta)};});
  return {original_constraints:'C_B=b(d*-d_B)-e b0^2, C_A=d*-a d_U-b d_B-e b0^2',exact_branch_examples:examples,unrestricted_stability_observable:edgeNorm};
}
console.log(JSON.stringify(replay(),null,2));
