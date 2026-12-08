// Exact finite checks for the original scalar filter. Run with node on this file.
"use strict";

const assert = (s, m) => { if (!s) throw new Error(m); };
const mod = (x,p) => ((x%p)+p)%p;
const key = (x,v) => x+","+v;
const point = s => s.split(",").map(Number);

function sumsets(p,C,q) {
  let sums = new Set([key(0,0)]);
  for (let i=0;i<q;i++) {
    const next=new Set();
    for (const old of sums) {
      const [x,y]=point(old);
      for (const [u,v] of C) next.add(key(mod(x+u,p),mod(y+v,p)));
    }
    sums=next;
  }
  const byX=new Map();
  for(const s of sums){const [x,y]=point(s);if(!byX.has(x))byX.set(x,[]);byX.get(x).push(y);}
  const D=new Set();
  for(const V of byX.values())for(const y of V)for(const z of V)D.add(mod(y-z,p));
  return [...D];
}

function triangle(p,L,x){
  let r=0; for(let i=0;i<L;i++)if(mod(i-x,p)<L)r++; return r;
}

function originalRows() {
  const p=8191,L=3,q=6; // For 13 vertical defects, 4*13*(24*3+1) <= p.
  const windows=[];for(let k=1-L;k<L;k++)windows.push([mod(k,p),triangle(p,L,mod(k,p))]);
  const radius=2*q*(L-1);
  const T=new Set();for(let j=-radius;j<=radius;j++)T.add(mod(j,p));
  const rows=[]; let tested=0,goodForms=0,purePairs=0,genuineBalanced=0;
  for(let h=0;h<5;h++){
    const w=[1,2,3,5,7][h], slope=4+h, off=h%3;
    const C=[[0,off],[0,off+w],[1,off+slope]].map(([x,y])=>[x,mod(y,p)]);
    const D=sumsets(p,C,q);
    const W=[...C,[2,off+2*slope+2*w]],weights=[14,16,32,1],den=63;
    assert(D.length===13 && D.includes(0),"actual sixfold difference fiber");
    const accepted=new Map(),testedBands=new Set();
    let totalPairs=0,totalBad=0,ac=0;
    for(let a=0;a<p;a++){
      const good=D.every(v=>v===0||!T.has(mod(a*v,p)));
      tested++;
      if(!good)continue;
      ac++; const m=new Map(),out=new Map();
      for(let i=0;i<W.length;i++){
        const y=mod(a*W[i][1],p);
        for(const [d,k] of windows) {
          const b=mod(y-d,p);
          m.set(b,(m.get(b)||0)+weights[i]*k);
          if(i===3)out.set(b,(out.get(b)||0)+weights[i]*k);
        }
      }
      assert([...m.values()].reduce((u,v)=>u+v,0)===den*L*L,"exact translated original mass");
      assert([...out.values()].reduce((u,v)=>u+v,0)===L*L,"exact translated contamination");
      for(const [b,x] of m){
        totalPairs+=x;totalBad+=out.get(b)||0;
        if(4*p*x<den*L*L||den*(out.get(b)||0)>8*x)continue;
        const id=a*p+b;accepted.set(id,1);purePairs++;
        const ids=C.map((z,i)=>triangle(p,L,mod(a*z[1]-b,p))>0?i:-1).filter(i=>i>=0).join(",");
        if(!testedBands.has(ids)){
          testedBands.add(ids); const S=ids===""?[]:ids.split(",").map(i=>C[+i]);
          assert(new Set(S.map(z=>z[0])).size===S.length,"original projection is single valued");
          const E=sumsets(p,S,q);assert(E.every(v=>v===0),"every balanced six-sum has zero original vector defect");genuineBalanced++;
        }
      }
    }
    assert(3*p<=4*ac,"three quarters of forms");
    assert(8*accepted.size>=3*L*p,"row density after simultaneous purity and mass");
    assert(totalPairs===ac*den*L*L && totalBad===ac*L*L,"all true translates");
    goodForms+=ac; rows.push(accepted);
  }
  const multi=new Map();for(const r of rows)for(const a of r.keys())multi.set(a,(multi.get(a)||0)+1);
  const max=Math.max(...new Set(multi.values()));
  assert(8*p*max>=3*L*rows.length,"one common form and intercept");
  return {prime:p,window:L,rows:rows.length,formsExamined:tested,acceptedForms:goodForms,
    positivePureFormInterceptRows:purePairs,distinctOriginalBands:genuineBalanced,maximumRowsAtOnePair:max};
}

function coordinateForms() {
  let fibers=0,inequalities=0;
  for(const p of [3,5,7,11]){
    for(const v of [[1,0],[0,1],[1,2],[2,1]]){
      const m=Array(p).fill(0);
      for(let a=0;a<p;a++)for(let b=0;b<p;b++)m[mod(a*v[0]+b*v[1],p)]++;
      assert(m.every(n=>n===p),"uniform vector probe fibers");fibers+=p;
    }
    for(let r=0;r<p;r++){
      const D=[[1,1],[1,2],[2,1]],T=new Set(Array.from({length:r},(_,i)=>i)),bad=new Set();
      for(let a=0;a<p;a++)for(let b=0;b<p;b++)
        if(D.some(v=>T.has(mod(a*v[0]+b*v[1],p))))bad.add(a*p+b);
      assert(p*bad.size<=D.length*T.size*p*p,"true union bound");inequalities++;
    }
  }
  return {scalarFibers:fibers,unionBounds:inequalities};
}
console.log(JSON.stringify({...originalRows(),...coordinateForms()},null,2));
