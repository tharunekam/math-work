'use strict';

function requireFact(ok, message) {
  if (!ok) throw new Error(message);
}
function mod(x, p) {
  return ((x % p) + p) % p;
}
function norm(x, p) {
  const u = mod(x, p);
  return Math.min(u, p-u);
}
function partition(n, step, width) {
  requireFact(n >= step*width && width > 0 && step > 0, 'room');
  const cells = [];
  for (let e=0; e<step; e++) {
    const count = Math.floor(n/step) + Number(e < n%step);
    const blocks = Math.floor(count/width);
    for (let b=0; b<blocks; b++) {
      cells.push({start:e+step*b*width,step,length:width+(b+1===blocks ? count%width : 0)});
    }
  }
  return cells;
}
function point(cell, t) {
  return cell.start + t*cell.step;
}
function checkPlanarCover() {
  let cases=0,boxes=0,originalSites=0,varyingInOneCover=0;
  for (const p of [7,11,13,17]) for (let n=4; n<=24; n++)
    for (let r=1; r<=3; r++) for (let M=2; M<=6; M++) {
      if (r*M>n) continue;
      for (let J=1; J<=2; J++) for (let L=2; L<=3; L++) {
        const coarse=partition(n,r,M), tiled=new Uint8Array(n*p),steps=new Set();
        for (const c of coarse) {
          const ds=[];
          for (let h=1; h*J<=c.length; h++) if ((r*h)%p) ds.push(h);
          const d=ds[mod(c.start+c.length,ds.length)];
          steps.add(d);
          for (const row of partition(c.length,d,J)) {
            const step=mod(r*d,p);
            requireFact(row.length>=J && row.length<2*J,'horizontal width');
            for (const vertical of partition(p,1,L)) {
              requireFact(vertical.length>=L && vertical.length<2*L,'vertical width');
              boxes++;
              for (let j=0;j<row.length;j++) for (let k=0;k<vertical.length;k++) {
                const x=point(c,point(row,j)), y=mod(step*point(vertical,k),p);
                requireFact(x>=0 && x<n && ++tiled[x*p+y]===1,'unique original site');
              }
            }
          }
        }
        requireFact(tiled.every(x => x===1),'exhaustive original sites');
        cases++; originalSites+=n*p; varyingInOneCover+=Number(steps.size>1);
      }
    }
  return {cases,boxes,originalSites,varyingInOneCover};
}
function checkAffineCharacterFreezing() {
  let inputs=0, certified=0, nonconstant=0, prefixes=0;
  const T=4, L=3;
  for (const p of [31,67,127]) for (let r=1;r<=3;r++) for (let d=1;d<=4;d++)
    for (const q of [1,2]) for (const s of [0,2]) for (let a=0;a<p;a++) for (let b=0;b<p;b++) {
      inputs++;
      const linear=norm((a+s*b)*r*d*q,p), square=norm(b*r*r*q,p);
      if (6*(L-1)*(linear+(T-1)*d*square)>p) continue;
      certified++; nonconstant+=Number(b!==0);
      for (let t=0;t<T;t++) for (let k=0;k<L;k++) {
        const actual=norm((a+(s+t*r)*b)*k*r*d*q,p);
        requireFact(6*actual<=p,'unit-radius chord at original site');
        prefixes++;
      }
    }
  requireFact(nonconstant>0,'nonconstant physical frequency');
  return {inputs,certified,nonconstant,prefixes};
}
const result={schema:1,planar:checkPlanarCover(),affinePhases:checkAffineCharacterFreezing()};
console.log(JSON.stringify(result,null,2));
