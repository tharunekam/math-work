// Exact integral controls for the three radial transport identities of the quartic.
const range = n => Array.from({length:n},(_,i) => i);
const add = (a,b,r=1) => a.map((x,i) => x+r*b[i]);
const scale = (a,r) => a.map(x => r*x);
const dot = (a,b) => a.reduce((s,x,i) => s+x*b[i],0);
const mv = (A,v) => A.map(row => dot(row,v));
const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
function requireEqual(a,b,id) {if (!eq(a,b)) throw Error(id+' '+JSON.stringify([a,b]));}
function cube(n,coeff) {
  const I=range(n); return I.map(i => I.map(j => I.map(k => coeff(...[i,j,k].sort((a,b)=>a-b)))));
}
function tests(n,s) {
  const I=range(n), X=I.map(i => +(i===0)), y=I.map(i => (i*i+s*i+5)%7-3);
  const seed=(i,j,k,l) => (i*i+11*j+7*k*k+l*l+17*s)%11-5;
  const prod=(c,v,w) => c.map(M => dot(v,mv(M,w)));
  const val=(J,u,v,w) => I.map(i => dot(u,J.map(C => prod(C,v,w)[i])));
  const raw=(c,J,v) => {
    const F=prod(c,v,v);
    return add(add(scale(prod(c,v,val(J,v,v,v)),2),val(J,F,v,v),5),val(J,v,v,F),-4);
  };
  // The derivative along r at 1 is the degree-four coefficient formula.
  const coefficient1=(fun) => I.map(i => (8*(fun(1)[i]-fun(-1)[i])-(fun(2)[i]-fun(-2)[i]))/12);
  const coefficient3=(fun) => I.map(i => ((fun(2)[i]-fun(-2)[i])-2*(fun(1)[i]-fun(-1)[i]))/12);
  const c=cube(n,(a,b,d) => seed(1+a,b,d,1));
  const J=I.map(l => cube(n,(a,b,d) => seed(a+1,b+1,d+1,l+2)));
  const F=prod(c,X,X), G=val(J,X,X,X);
  const gradH=I.map(i => 3*F[i]+dot(X,prod(J[i],X,X)));
  requireEqual(dot(X,raw(c,J,X)),5*dot(gradH,F)-15*dot(F,F)-2*dot(F,G),'radial scalar contraction');
  // F=0 and its first derivative are imposed at X=e0.
  const cf=cube(n,(a,b,d) => b===0?0:seed(a+1,b,d,3));
  const Jf=I.map(l => cube(n,(a,b,d) => b===0?-2*cf[0][d][l]:seed(a,b+1,d,l+1)));
  const L=cf[0], A=Jf[0][0], along=t => raw(cf,Jf,add(X,y,t));
  requireEqual(coefficient1(along),add(add(scale(mv(L,mv(A,y)),4),mv(A,mv(L,y)),-8),mv(L,mv(L,y)),-24),'first polar coefficient');
  // L=0 and all of its first derivatives are imposed at the same X.
  const cl=cube(n,(a,b,d) => a===0?0:seed(a,b,d,2));
  const Jl=I.map(l => cube(n,(a,b,d) => a===0?-cl[l][b][d]:seed(a,b,d+1,l)));
  const H=prod(cl,y,y), B=prod(Jl[0],y,y);
  const c3=coefficient3(t => raw(cl,Jl,add(X,y,t)));
  requireEqual(c3,add(add(scale(prod(cl,y,B),2),prod(cl,y,H),-10),prod(Jl[0],y,H),-4),'third polar coefficient');
  requireEqual(dot(c3,y),-2*dot(H,B)-10*dot(H,H),'third coefficient contraction');
  return 4;
}
let checks=0; for(const n of [2,3,4,5]) for(let s=0;s<15;s++) checks+=tests(n,s);
console.log(JSON.stringify({integer_identities:checks,dimensions:[2,3,4,5],samples_per_dimension:15,
  tested:['scalar radial contraction','first polar transport','third polar transport','third contraction']},null,2));
