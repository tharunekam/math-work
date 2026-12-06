import {evaluateMinors} from './verify-cubic-orbit-injectivity.mjs';

function mixedProjection() {
  const p=1009,mod=x=>(x%p+p)%p;
  let state=299,checks=0;
  const rnd=()=>(state=state*48271%2147483647)%p;
  const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
  const sum=a=>mod(a.reduce((s,x)=>s+x,0)),dot=(x,y)=>sum(x.map((a,i)=>a*y[i]));
  for(const n of [2,3,4,5])for(let rep=0;rep<12;rep++) {
    const d=n+1,tuple=(...x)=>x.sort((a,b)=>a-b).join(',');
    const tensorEntries=new Map(), jetEntries=new Map(), qEntries=new Map();
    const take=(m,k)=>{if(!m.has(k))m.set(k,rnd());return m.get(k)};
    const q=(i,j)=>take(qEntries,tuple(i,j));
    function ordinary(l,o,i,j){return take(jetEntries,[l,tuple(o,i,j)].join('/'))}
    const supported=(l,o,i,j)=>l&&o&&i&&j ? ordinary(l,o,i,j) : 0;
    const c0=(o,i,j)=>o===0&&i===0&&j===0?7:0;
    const c2=(o,i,j)=>{let normal=[o,i,j].filter(a=>a!==0);return normal.length===2?q(...normal):0};
    const r=(o,i,j)=>o&&i&&j?take(tensorEntries,tuple(o,i,j)):0;
    const x=[0,...arr(n,rnd)];
    function applyJ(j,v,y,z){
      return arr(d,o=>sum(v.map((a,l)=>sum(y.map((b,i)=>sum(z.map((c,k)=>mod(a*b)*c%p*j(l,o,i,k))))))));
    }
    function raw(c,j){
      const product=(y,z)=>arr(d,o=>sum(y.map((a,i)=>sum(z.map((b,k)=>a*b%p*c(o,i,k))))));
      const f=product(x,x),g=applyJ(j,x,x,x),c1=product(x,g),c2=applyJ(j,f,x,x),c3=applyJ(j,x,x,f);
      return c1.map((a,i)=>mod(2*a+5*c2[i]-4*c3[i]));
    }
    const zero=arr(d,()=>0),g=applyJ(supported,x,x,x);
    const predicted=[mod(2*sum(x.map((a,i)=>i?sum(g.map((b,j)=>j?a*b%p*q(i,j):0)):0))),...zero.slice(1)];
    const eq=(a,b)=>{if(a.some((v,i)=>v!==b[i]))throw Error('mixed normal component');checks++};
    eq(raw(c0,ordinary),zero);
    eq(raw(c2,supported),predicted);
    const direct = raw(r,supported);
    eq([direct[0]], [0]);
  }
  return {seed:299,prime:p,dimensionsOfHyperplane:[2,3,4,5],samples:48,comparisons:checks};
}

function phaseObstruction() {
  const mod=x=>(x%1009+1009)%1009, E=[0,1,2], columns=[];
  const cubic=(i,j,k) => i<2&&j<2&&k<2 ? [1,0,-1,0][i+j+k] : 0;
  const rotatedSlot=(a,u,v)=> a===0 ? cubic(1,u,v) : -cubic(0,u,v);
  function phase(l,i,j,k){
    if(l===2&&i<2&&j<2&&k<2) return k===0 ? cubic(i,j,1) : -cubic(i,j,0);
    if(l<2&&[i,j,k].filter(x=>x===2).length===1) {
      const [u,v]=[i,j,k].filter(x=>x<2);
      return 3*rotatedSlot(l,u,v);
    }
    return 0;
  }
  for(let i=0;i<3;i++)for(let j=i;j<3;j++)for(let k=j;k<3;k++)for(let l=0;l<3;l++)if([i,j,k,l].filter(a=>a===2).length===2){
    const key=[i,j,k].join('');
    columns.push({C:cubic,J:(a,b,c,d)=>a===l&&[b,c,d].sort().join('')===key?1:0});
  }
  columns.push({C:(i,j,k)=>i===2&&j===2&&k===2?1:0,J:phase});
  const sum=v=>v.reduce((a,b)=>a+b,0);
  function evaluate(c,j,x){
    const C=(x,y)=>E.map(o=>sum(E.map(i=>sum(E.map(k=>c(o,i,k)*x[i]*y[k])))));
    const J=(v,x,y)=>E.map(o=>sum(E.map(l=>sum(E.map(i=>sum(E.map(k=>j(l,o,i,k)*v[l]*x[i]*y[k])))))));
    const f=C(x,x), scalar=C(x,J(x,x,x)),t=J(f,x,x),w=J(x,x,f);
    return E.map(i=>2*scalar[i]+5*t[i]-4*w[i]);
  }
  let basis=[],sel=[],rank=0,det=1;
  for(const a of [-1,0,1,2])for(const b of [-1,0,1,2])for(const n of [-1,0,1,2]){
    const x=[a,b,n],vals=columns.map(c=>evaluate(c.C,c.J,x));
    for(const o of E){
      const row=vals.map(v=>mod(v[o]));
      for(let i=0;i<columns.length;i++){
        const k=row[i];if(!k)continue;
        if(basis[i]){for(let j=i+1;j<row.length;j++)row[j]=mod(row[j]-k*basis[i][j]);continue;}
        sel.push([a,b,n,o]);let inv=1;for(let p=0;p<1007;p++)inv=inv*k%1009;
        let switches=0;for(let j=0;j<i;j++)if(!basis[j])switches++;
        det=mod(det*k*(switches%2?-1:1));for(let j=i+1;j<row.length;j++)row[j]=mod(row[j]*inv);
        basis[i]=row;rank++;break;
      }
    }
  }
  const matrix=sel.map(([a,b,c,output]) => columns.map(({C,J}) => evaluate(C,J,[a,b,c])[output]));
  const m=matrix.map(row=>row.map(BigInt));
  let previous=1n, sign=1n;
  for(let i=0;i<m.length-1;i++){
    let pivot=i;
    while(pivot<m.length && m[pivot][i]===0n) pivot++;
    if(pivot===m.length) throw new Error('Singular integer minor');
    if(pivot!==i){[m[pivot],m[i]]=[m[i],m[pivot]];sign=-sign;}
    for(let j=i+1;j<m.length;j++)for(let k=i+1;k<m.length;k++)
      m[j][k]=(m[i][i]*m[j][k]-m[j][i]*m[i][k])/previous;
    previous=m[i][i];
  }
  const exact=sign*m.at(-1).at(-1);
  return {rank,columns:columns.length,determinant:det,integerDeterminant:exact.toString(),matrix,rows:sel};
}

const cases = {
  "perazzo": {
    "characters": [
      0,
      3,
      0,
      1,
      2
    ],
    "retainedMasks": [
      0,
      1,
      3
    ],
    "entries": {
      "0,3,3": 1,
      "1,3,4": 1,
      "2,4,4": 1
    }
  },
  "spectatorCube": {
    "characters": [
      0,
      3,
      0,
      1,
      2,
      0
    ],
    "retainedMasks": [
      0,
      1,
      3
    ],
    "entries": {
      "0,3,3": 1,
      "1,3,4": 1,
      "2,4,4": 1,
      "5,5,5": 1
    }
  },
  "spectatorSquare": {
    "characters": [
      0,
      1,
      0,
      0,
      1,
      2
    ],
    "retainedMasks": [
      0,
      1,
      2,
      3
    ],
    "entries": {
      "0,3,3": 1,
      "1,3,4": 1,
      "2,4,4": 1,
      "3,5,5": 1
    }
  },
  "chordal": {
    "characters": [
      0,
      1,
      0,
      1,
      0
    ],
    "retainedMasks": [
      0,
      1
    ],
    "entries": {
      "0,2,4": 1,
      "1,2,3": 2,
      "0,3,3": -2,
      "1,1,4": -2,
      "2,2,2": -6
    }
  }
};
const singular = [];
for (const realPart of [false, true]) {
  for (const [family, options] of Object.entries(cases)) {
    const dimension = options.characters.length;
    const result = evaluateMinors({dimension, extra:0, realPart, family, ...options});
    singular.push({family, realPart, realDimension:result.realDimension,
      sectors:result.sectors.map(({weight, ...data}) => ({mask:options.retainedMasks[weight], ...data}))});
  }
}
const receipt = {mixedProjection:mixedProjection(), phase:phaseObstruction(), singular};
console.log(JSON.stringify(receipt,null,2));
