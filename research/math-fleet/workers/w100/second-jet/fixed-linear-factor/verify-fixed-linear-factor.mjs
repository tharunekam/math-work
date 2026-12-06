// Fixed-linear-factor projections of the unmodified 2,5,-4 quartic.
function evaluate(d, seed) {
  const I=Array.from({length:d},(_,i)=>i), range=(n,f)=>Array.from({length:n},(_,i)=>f(i));
  const val=(i,j,k)=>(31*i+7*j*j+13*k+3*seed*seed+5*seed*i)%17-8;
  const add=(a,b,r=1)=>a.map((x,i)=>x+r*b[i]), scale=(a,r)=>a.map(x=>r*x);
  const divide=(a,d)=>a.map(x=>{if(!Number.isSafeInteger(x)||x%d!==0)throw Error('inexact coefficient division');return x/d;});
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0), mv=(A,x)=>A.map(r=>dot(r,x));
  const matrix=f=>I.map(i=>I.map(j=>f(i,j))), sym=(l)=>matrix((i,j)=>val(Math.min(i,j)+l,Math.max(i,j)+2,l));
  const zero=I.map(()=>0), Z=matrix(()=>0), A=sym(2), P=sym(5).map(r=>r.map(x=>4*x));
  const M=matrix((i,j)=>val(i+1,j+1,3)-val(j+1,i+1,3)), N=matrix((i,j)=>5*P[i][j]/4+M[i][j]);
  const D=I.map(i=>sym(i+3)), b=I.map(i=>val(i,4,5)), S=I.map(i=>val(i,8,1)), u=I.map(i=>val(i,2,2));
  const v=I.map(i=>val(i,1,3)), c=val(1,4,1), k=val(2,4,1);
  const vec=(w,t)=>[...w,t], tang=a=>a.slice(0,-1), norm=a=>a.at(-1);
  function product(A,b,c,x,y) {
    const X=tang(x),Y=tang(y),sx=norm(x),sy=norm(y);
    return vec(add(add(scale(mv(A,X),sy),mv(A,Y),sx),b,sx*sy),
      dot(X,mv(A,Y))+sx*dot(b,Y)+sy*dot(b,X)+c*sx*sy);
  }
  function rows(A0, DA, P0, N0, u0, S0, k0) {
    function C(x,y) { return product(A0,b,c,x,y); }
    function J(w,x,y) {
      const W=tang(w),sw=norm(w);
      const A1=matrix((i,j)=>sw*P0[i][j]+dot(W,DA.map(T=>T[i][j])));
      return product(A1,add(mv(N0,W),u0,sw),dot(S0,W)+k0*sw,x,y);
    }
    const q=t=>{
      const x=vec(v,t), f=C(x,x);
      return add(add(scale(C(x,J(x,x,x)),2),J(f,x,x),5),J(x,x,f),-4);
    };
    const a=q(0),p=q(1),m=q(-1),p2=q(2),m2=q(-2);
    const difference=add(p,m,-1), difference2=add(p2,m2,-1), total=add(add(p,m),a,-2);
    const fourth=divide(add(add(add(p2,m2),a,-2),total,-4),24);
    const third=divide(add(difference2,difference,-2),12);
    return [a,add(divide(difference,2),third,-1),add(divide(total,2),fourth,-1),third,fourth];
  }
  let count=0;
  function need(a,b,id) {
    const left=Array.isArray(a)?a:[a],right=Array.isArray(b)?b:[b];
    if(left.length!==right.length||left.some((v,i)=>!Number.isSafeInteger(v)||!Number.isSafeInteger(right[i])||v!==right[i]))throw Error(id);
    count++;
  }
  const q=dot(v,mv(A,v)), bX=dot(b,v);
  const DX=matrix((i,j)=>dot(v,D.map(T=>T[i][j]))), h=dot(v,mv(DX,v));
  const general=rows(A,D,P,N,u,S,k);
  need(tang(general[0]),add(scale(mv(A,v),2*h),mv(DX,v),-4*q),'A tangent s^0');
  const dZero=I.map(()=>Z);
  const first=rows(A,dZero,P,N,u,S,k), p=dot(v,mv(P,v));
  need(norm(first[0]),0,'A normal s^0 after polarization');
  need(tang(first[1]),add(scale(mv(A,v),7*p),add(mv(P,v),mv(M,v),-4),q),'A tangent s^1');
  const rest=rows(A,dZero,Z,Z,u,S,k);
  need(tang(rest[2]),add(scale(mv(A,v),2*dot(add(S,u,2),v)),u,q),'A tangent s^2');
  need(norm(rest[1]),q*dot(add(scale(u,6),S,-4),v),'A normal s^1');
  const finalA=rows(A,dZero,Z,Z,zero,zero,k);
  need(tang(finalA[3]),scale(mv(A,v),2*k),'A tangent s^3');
  const freeN=matrix((i,j)=>val(i+8,j+2,1));
  const line=rows(Z,dZero,Z,freeN,u,S,k);
  need(tang(line[2]),add(scale(b,4*dot(v,mv(freeN,v))),mv(freeN,v),-8*bX),'b tangent s^2');
  const bOnly=rows(Z,dZero,Z,Z,u,S,k);
  need(tang(bOnly[3]),add(scale(b,2*dot(add(S,u,2),v)),u,2*bX),'b tangent s^3');
  need(norm(bOnly[2]),bX*dot(add(scale(u,16),S,-6),v),'b normal s^2');
  need(tang(rows(Z,dZero,Z,Z,zero,zero,k)[4]),scale(b,2*k),'b tangent s^4');
  return count;
}
let checked=0;
for(let d=1;d<=4;d++)for(let seed=0;seed<19;seed++)checked+=evaluate(d,seed);
console.log(JSON.stringify({exact_coefficient_tests:checked,tangent_dimensions:[1,2,3,4],samples_per_dimension:19},null,2));
