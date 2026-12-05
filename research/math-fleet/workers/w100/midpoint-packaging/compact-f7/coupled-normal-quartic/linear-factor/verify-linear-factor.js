'use strict';

function verify() {
  const base = 16n;
  const poly = (n) => n === 0 || n === 0n ? new Map() : new Map([[0n, BigInt(n)]]);
  const variable = (i) => new Map([[base ** BigInt(i), 1n]]);
  const plus = (...ps) => {
    const answer = new Map();
    for (const p of ps) for (const [m,c] of p) {
      const v = (answer.get(m) || 0n) + c;
      if (v) answer.set(m,v); else answer.delete(m);
    }
    return answer;
  };
  const product = (...ps) => ps.reduce((p,q) => {
    const t = [];
    for (const [i,a] of p) for (const [j,b] of q) t.push(new Map([[i+j,a*b]]));
    return plus(...t);
  }, poly(1));
  const times = (n,...p) => product(poly(n),...p);
  const minus = (p,q) => plus(p,times(-1,q));
  const dot = (u,v) => plus(...u.map((p,i)=>product(p,v[i])));
  const grad = (p,n) => Array.from({length:n},(_,i) => {
    const w=base**BigInt(i), q=new Map();
    for (const [m,c] of p) { const e=m/w%base; if(e) q.set(m-w,e*c); }
    return q;
  });
  const atZero = (p,i) => {
    const w=base**BigInt(i);
    return new Map([...p].filter(([m])=>m/w%base===0n));
  };
  const transpose=M=>M[0].map((_,j)=>M.map(row=>row[j]));
  const mv=(M,v)=>M.map(row=>dot(row,v));
  const sumVector=(a,...others)=>a.map((p,i)=>plus(p,...others.map(o=>o[i])));
  const mulVector=(n,x)=>x.map(p=>times(n,p));
  const dF=(F,X)=>F.map(p=>grad(p,X.length));
  const coords=n=>Array.from({length:n},(_,i)=>variable(i));
  let checks=0;
  function equal(p,q,name) {
    if(minus(p,q).size) throw Error('failed '+name);
    checks++;
  }
  function vectorEq(v,w,name) { v.forEach((p,i)=>equal(p,w[i],name+' '+i)); }
  const hessianAt=(H,Y)=>H.map(row=>row.map(p=>plus(...[...p].map(([w,c])=>{
    if(w===0n) return poly(c);
    let i=0; while(base**BigInt(i)<w)i++;
    if(base**BigInt(i)!==w) throw Error('Hessian is not linear');
    return times(c,Y[i]);
  }))));
  const scalarVector=(f,X,M)=>{
    const F=grad(f,X.length), H=dF(F,X);
    return sumVector(mulVector(5,mv(transpose(M),F)),mulVector(-2,mv(H,mv(M,X))));
  };
  for (let m=2;m<=5;m++) for(let choice=0;choice<3;choice++) for(let seed=1;seed<=3;seed++){
    const X=coords(m+1), x=X.slice(0,m), z=X[m];
    const diag=x.map((_,i)=>choice===0?2:(choice===2&&i===m-1)?0:i%3===2?-3:i===m-1?4:2);
    const Dx=x.map((u,i)=>times(diag[i],u));
    const h=x.map((_,i)=>poly((i%2?-1:1)*(i+2))), Q=dot(x,Dx), hx=dot(h,x);
    const f=product(z,plus(Q,times(2,z,hx),times(seed,z,z)));
    const M=X.map((_,i)=>X.map((_,j)=>poly(((5*i+7*j+seed)%9)-4)));
    const N=M.slice(0,m).map(row=>row.slice(0,m)), MX=mv(M,X), l=M[m][m];
    const px=dot(M[m].slice(0,m),x), Nx=mv(N,x), u=plus(dot(Dx,Nx),times(2,hx,px));
    const g=plus(...x.map((v,i)=>times(i+1,v,v,v)),times(5,l,z,Q),product(z,z,hx),product(z,z,z));
    const F=grad(f,m+1), H=dF(F,X), G=grad(g,m+1), J=dF(G,X);
    const V=sumVector(mv(H,G),mulVector(-2,mv(J,F)),mv(H,mv(H,MX)),
      mulVector(5,mv(H,mv(M,F))),mulVector(-2,mv(hessianAt(H,MX),F)));
    const target=Dx.map((v,i)=>times(4,minus(product(v,u),product(Q,plus(times(diag[i],Nx[i]),times(2,h[i],px))))));
    vectorEq(V.slice(0,m).map(v=>atZero(v,m)),target,'horizontal active equation');
    equal(atZero(dot(scalarVector(f,X,M),F),m),product(Q,minus(times(5,l,Q),times(4,u))),'horizontal scalar equation');
  }
  for(let s=1;s<=4;s++){
    const X=coords(s+2), v=X.slice(0,s), Y=X[s], z=X[s+1], k=3, l=4, a=5, e=-1, w=4;
    const D=v.map((_,i)=>i%2?-3:2), dv=v.map((v,i)=>times(D[i],v)), Q=dot(v,dv);
    const u=v.map((_,i)=>i+1), d=v.map((_,i)=>2-i);
    const f=product(z,plus(Q,times(2*k,Y,z)));
    const A=X.map((_,i)=>X.map((_,j)=>poly(i<s?(j<s?(i===j?a:0):j===s?0:u[i]):i===s?(j<s?d[j]:j===s?e:w):j===s+1?l:0)));
    const expected=[...v.map((v,i)=>plus(times(6*a-4*l,z,dv[i]),times(10*k*d[i]-4*D[i]*u[i],z,z))),
      times(10*k*e-8*k*l,z,z),plus(...v.map((v,i)=>times(6*u[i]*D[i]-8*k*d[i],z,v)),times(2*k*w,z,z),times(4*k*(3*l-2*e),Y,z))];
    vectorEq(scalarVector(f,X,A),expected,'corank-one scalar vector');
  }
  for(let m=2;m<=5;m++){
    const X=coords(m+1),v=X.slice(0,m),z=X[m],l=4,a=5,c=-2;
    const D=v.map((_,i)=>i%2?-3:2),dv=v.map((v,i)=>times(D[i],v)),Q=dot(v,dv),u=v.map((_,i)=>i+1);
    const f=product(z,plus(Q,times(c,z,z)));
    const A=X.map((_,i)=>X.map((_,j)=>poly(i<m?(j<m?(i===j?a:0):u[i]):j===m?l:0)));
    const expected=[...v.map((v,i)=>plus(times(6*a-4*l,z,dv[i]),times(-4*D[i]*u[i],z,z))),
      plus(...v.map((v,i)=>times(6*u[i]*D[i],z,v)),times(3*c*l,z,z))];
    vectorEq(scalarVector(f,X,A),expected,'invertible scalar vector');
  }
  const X=coords(4),[x,y,t,z]=X;
  const f=product(z,plus(product(plus(x,z),plus(x,z)),product(y,y),times(2,t,z)));
  const M=[[0,-1,0,0],[1,0,0,-4],[0,-2,0,0],[0,0,0,0]].map(r=>r.map(poly));
  equal(dot(scalarVector(f,X,M),grad(f,4)),poly(0),'rank-four scalar exception');
  const skewSum=plus(M[1][3],M[3][1]); if(!skewSum.size) throw Error('M unexpectedly skew');
  return {ring:'integer sparse polynomials',horizontal_dimensions:[2,3,4,5],tested_equalities:checks,rank_four_scalar_exception:true};
}
if(typeof module!=='undefined') console.log(JSON.stringify(verify(),null,2));
