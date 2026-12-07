'use strict';
const mod=(x,p)=>((x%p)+p)%p;
const centered=(x,p)=>{const t=mod(x,p);return 2*t>p?t-p:t;};
function demand(b,label){if(!b)throw Error(label);}
function det(cols){
  const r=cols.length;
  if(r===0)return 1;
  if(r===1)return cols[0][0];
  let value=0;
  for(let j=0;j<r;j++){
    const sub=cols.filter((_,i)=>i!==j).map(c=>c.slice(1));
    value+=(j%2?-1:1)*cols[j][0]*det(sub);
  }
  demand(Number.isSafeInteger(value),'exact integer minor');return value;
}
function rankMod(cols,p){
  if(!cols.length)return 0;
  const basis=Array(cols[0].length).fill(null);
  for(const v of cols){const w=v.map(x=>mod(x,p));for(let i=0;i<w.length;i++)if(w[i]){
    if(!basis[i]){basis[i]=w;break;}
    const a=basis[i][i],b=w[i];for(let j=i;j<w.length;j++)w[j]=mod(w[j]*a-b*basis[i][j],p);
  }}
  return basis.filter(x=>x).length;
}
function compress(p,chars,L,minUnit=1){
  const d=chars.length, lifts=x=>chars.map(a=>centered(a*x,p));
  const g=v=>[v[0],...v.slice(1).map((e,j)=>{
    const n=e-chars[j+1]*v[0];demand(n%p===0,'integer digit');return n/p;
  })].map(x=>mod(x,p));
  const small=[];for(let x=1;x<p;x++){const v=lifts(x);if(v.every(a=>Math.abs(a)<=L))small.push({x,v});}
  demand((d+1)*L<p/2,'overshoot margin');
  let basis=null,d0=null;
  function choose(i,sel){
    if(basis)return;
    if(sel.length===d){let value=det(sel.map(s=>s.v));if(Math.abs(value)>=minUnit*p**(d-1)){basis=sel.slice();d0=value;}return;}
    for(let j=i;j<small.length&&!basis;j++)choose(j+1,[...sel,small[j]]);
  }
  choose(0,[]);
  demand(basis,'full lift rank');const factor=p**(d-1),mSigned=d0/factor;
  demand(Number.isInteger(mSigned)&&Math.abs(mSigned)>0&&Math.abs(mSigned)<p,'invertible determinant quotient');
  const sg=Math.sign(mSigned),m=Math.abs(mSigned);let steps=0,maxRadius=0,maxCoefficients=0,maxScheduleDiscrepancy=0;
  for(const point of small){
    const coeff=basis.map((_,i)=>sg*det(basis.map((a,j)=>j===i?point.v:a.v))/factor);
    demand(coeff.every(Number.isSafeInteger),'integer minors');
    for(let j=0;j<d;j++)demand(m*point.v[j]===basis.reduce((v,b,i)=>v+coeff[i]*b.v[j],0),'Cramer relation');
    const types=[{x:point.x,v:point.v,n:m},...basis.map((b,i)=>({x:b.x,v:b.v,n:-coeff[i]}))].filter(t=>t.n);
    const events=[];
    types.forEach((t,i)=>{for(let j=1;j<=Math.abs(t.n);j++)events.push({i,j,den:Math.abs(t.n)});});
    events.sort((a,b)=>a.j*b.den-b.j*a.den||a.i-b.i);
    const now=Array(types.length).fill(0),sum=Array(d).fill(0);let at=0,totalG=Array(d).fill(0);
    for(const e of events){
      const t=types[e.i],sgn=Math.sign(t.n);now[e.i]++;
      for(let i=0;i<types.length;i++){
        const error=Math.abs(now[i]*e.den-e.j*Math.abs(types[i].n));demand(error<=e.den,'bounded time discrepancy');
        maxScheduleDiscrepancy=Math.max(maxScheduleDiscrepancy,error/e.den);
      }
      for(let j=0;j<d;j++)sum[j]+=sgn*t.v[j];at=mod(at+sgn*t.x,p);
      const vv=lifts(at),gg=g(vv),h=g(t.v);for(let j=0;j<d;j++){
        demand(sum[j]===vv[j]&&Math.abs(sum[j])<=(d+1)*L,'confined walk');
        totalG[j]=mod(totalG[j]+sgn*h[j],p);demand(totalG[j]===gg[j],'actual local law');
        maxRadius=Math.max(maxRadius,Math.abs(sum[j]));
      }
    }
    demand(at===0&&sum.every(v=>v===0)&&totalG.every(v=>v===0),'closed walk');
    steps+=events.length;maxCoefficients=Math.max(maxCoefficients,...coeff.map(Math.abs));
  }
  const outRank=rankMod(small.map(x=>g(x.v)),p);
  demand(outRank===d,'genuine local feature rank');
  return {p,characters:chars,centeredRadius:L,nonzeroSmallInputs:small.length,basisInputs:basis.map(v=>v.x),selectedIntegerMinor:d0,commonDivisor:factor,unitDenominator:m,coefficientMaximum:maxCoefficients,confinedSignedSteps:steps,largestObservedPartialRadius:maxRadius,permittedPartialRadius:(d+1)*L,largestSchedulingDiscrepancy:maxScheduleDiscrepancy,actualImageRank:outRank};
}
const cases=[[101,[1],5],[2017,[1,43],90],[5003,[1,97],120],[65537,[1,307,3187],2400],[65537,[1,307,3187],3600,4], [2017,[1,43],145,2]];
console.log(JSON.stringify({cases:cases.map(e=>compress(...e))},null,2));
