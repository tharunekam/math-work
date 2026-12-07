// Exact polynomial-spectrum replay for base-specific reflection corrections.
// Node.js standard library only. Run node replay-relative-minimum.cjs.
'use strict';

function key(a) { return a[0] + ',' + a[1]; }

function reflectionData(points) {
  const lookup = new Set(points.map(key));
  let best;
  for (let i = 0; i < points.length; i++) {
    for (let j = 0; j < i; j++) {
      const [x,y] = points[i], [X,Y] = points[j];
      const u=X-x, v=Y-y, norm=u*u+v*v;
      let moved=0;
      // Reflect in the perpendicular bisector u*zx + v*zy = (X²+Y²-x²-y²)/2.
      for (const [zx,zy] of points) {
        const delta = 2*(u*zx+v*zy) - (X*X+Y*Y-x*x-y*y);
        if (delta === 0 || (delta*u)%norm || (delta*v)%norm) continue;
        if (lookup.has(key([zx-delta*u/norm, zy-delta*v/norm]))) moved++;
      }
      if (moved%2) throw Error('Incomplete reflected edge');
      if (!best || moved>best.moved) best={moved,x,y,X,Y};
    }
  }
  return best;
}

function subsetPoints(mask, transform) {
  const B=[];
  for(let i=0;i<9;i++) if ((mask>>i)&1) B.push(transform([i%3, Math.floor(i/3)]));
  return B;
}
function baseCount(B) {
  const D=new Set();
  for(let i=0;i<B.length;i++) for(let j=0;j<i;j++)
    D.add((B[i][0]-B[j][0])**2 + (B[i][1]-B[j][1])**2);
  return D.size;
}

// Each coordinate is an integer affine polynomial in independent real variables;
// all coordinates are scaled by 2 to avoid midpoints with fractional coefficients.
function witness(B,a,b,axis) {
  const dim=2*a+b+1;
  const blank=()=>Array(dim).fill(0);
  const pair=(x,y)=>{const X=blank(),Y=blank();X[0]=x;Y[0]=y;return [X,Y]};
  const data=B.map(([x,y])=>pair(2*x,2*y));
  for(let i=0;i<a;i++) {
    const P=pair(0,0);P[0][1+2*i]=2;P[1][2+2*i]=2;data.push(P);
  }
  for(let i=0;i<b;i++) {
    const P=pair(axis.x+axis.X,axis.y+axis.Y);
    P[0][1+2*a+i]=axis.Y-axis.y;
    P[1][1+2*a+i]=axis.x-axis.X;
    data.push(P);
  }
  return data;
}
function polynomial(Q,P) {
  const dx=P[0].map((x,i)=>x-Q[0][i]), dy=P[1].map((y,i)=>y-Q[1][i]);
  const terms=[];
  for(let i=0;i<dx.length;i++) for(let j=i;j<dx.length;j++) {
    const v=(i===j?1:2)*(dx[i]*dx[j]+dy[i]*dy[j]);
    if(v) terms.push(i+','+j+'='+v);
  }
  return terms.join(';');
}
function spectrum(data) {
  const labels = new Set();
  for(let i=0;i<data.length;i++) for(let j=0;j<i;j++) {
    const v=polynomial(data[i],data[j]);
    if(v==='') throw Error('Coincident sites');
    labels.add(v);
  }
  return labels.size;
}
function main() {
  const transforms=[([x,y])=>[x,y],([x,y])=>[3*x+y,x+2*y]];
  const results={bases:0,tests:0,pairs:0,rankCases:0,maxRank:0,mirrorPairs:{}};
  for(const transform of transforms) for(let mask=1;mask<512;mask++) {
    const B=subsetPoints(mask,transform), h=B.length;
    if(h<2) continue;
    const axis=reflectionData(B), M=axis.moved/2, DB=baseCount(B);
    results.bases++;results.mirrorPairs[M]=(results.mirrorPairs[M]||0)+1;
    for(let a=0;a<=3;a++) for(let b=0;b<=3;b++) {
      const s=a+b, expected=DB+s*h+s*(s-1)/2-b*M;
      const U=witness(B,a,b,axis), seen=spectrum(U);
      if (seen!==expected) throw Error(JSON.stringify({B,a,b,M,seen,expected}));
      results.tests++;results.pairs+=U.length*(U.length-1)/2;
      results.maxRank=Math.max(results.maxRank,2*a+b);
      if(b<=1) results.rankCases++;
    }
  }
  return results;
}
if(typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(main(),null,2));
if(typeof module!=='undefined') module.exports={reflectionData,subsetPoints,witness,polynomial};
