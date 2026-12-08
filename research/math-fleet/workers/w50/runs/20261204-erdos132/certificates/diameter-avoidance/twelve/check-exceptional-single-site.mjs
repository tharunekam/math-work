import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

// Work over Q for the centred hexagon and Q[t]/(t³−5t²+6t−1) for the heptagon.
// The three coordinates of every element are integers throughout elimination.
function buildRoot(root,mode) {
  const hept=mode==='hept', v=c=>[BigInt(c),0n,0n],zero=v(0),one=v(1),pal=hept?[one,[0n,1n,0n],[1n,-2n,1n]]:[one,v(4),v(3)];
  const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(k,a)=>a.map(x=>BigInt(k)*x),isZero=a=>a.every(x=>x===0n),eq=(a,b)=>isZero(sub(a,b));
  const mul=(a,b)=>{if(!hept)return v(a[0]*b[0]);const t=[0n,0n,0n,0n,0n];for(let i=0;i<3;i++)for(let j=0;j<3;j++)t[i+j]+=a[i]*b[j];for(let i=4;i>=3;i--){t[i-3]+=t[i];t[i-2]-=6n*t[i];t[i-1]+=5n*t[i];}return t.slice(0,3);};
  const neg=a=>scale(-1,a),sq=a=>mul(a,a);
  // The first three original hexagon vertices are collinear. Interchanging
  // old sites two and three gives a nondegenerate Gram frame in both charts.
  const perm=hept?[0,1,2,3,4,5,6]:[0,1,3,2,4,5,6],M=perm.map(()=>perm.map(()=>zero));let cur=0;
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)M[i][j]=M[j][i]=pal[+root[cur++]];
  const m=perm.map(i=>perm.map(j=>M[i][j])),A=m[0][1],C=m[0][2],T=sub(add(A,C),m[1][2]),G=sub(scale(4,mul(A,C)),sq(T));
  // Affine rows record a constant followed by coefficients of the two
  // possible fresh squared lengths. G is the determinant of the doubled Gram matrix.
  const radd=(a,b)=>a.map((x,i)=>add(x,b[i])),rsub=(a,b)=>a.map((x,i)=>sub(x,b[i])),rmap=(c,a)=>a.map(x=>mul(c,x)),kon=a=>[a,zero,zero];
  const co=perm.map((_,i)=>{const w=sub(add(A,m[0][i]),m[1][i]),z=sub(add(C,m[0][i]),m[2][i]);
    return [sub(scale(2,mul(C,w)),mul(T,z)),sub(scale(2,mul(A,z)),mul(T,w))]});
  return function check(code) {
    const base=hept?5:4,col=perm.map((_,i)=>Math.floor(code/base**i)%base+(hept?0:1));
    if(!col.includes(4))return 'no-diameter';
    if(hept&&new Set(col).size<=3)return 'centroid';
    const z=col.map(x=>x<3?kon(pal[x]):x===3?[zero,one,zero]:[zero,zero,one]);
    const U=radd(kon(A),rsub(z[0],z[1])),V=radd(kon(C),rsub(z[0],z[2]));
    const rows=[3,4,5,6].map(i=>radd(rmap(G,rsub(rsub(z[i],z[0]),kon(m[0][i]))),radd(rmap(co[i][0],U),rmap(co[i][1],V))));
    // Eliminate each active fresh length by multiplying rows through the pivot.
    // Zero testing is exact in the cubic field, including at every real conjugate.
    const active=[1,2].filter(j=>col.includes(j+2)),pivot=[];
    for(const j of active){const i=rows.findIndex((r,i)=>i>=pivot.length&&!isZero(r[j]));if(i<0)continue;
      const k=pivot.length;[rows[k],rows[i]]=[rows[i],rows[k]];const p=rows[k][j];
      for(let i=0;i<rows.length;i++){if(i===k||isZero(rows[i][j]))continue;rows[i]=rsub(rmap(p,rows[i]),rmap(rows[i][j],rows[k]));}
      pivot.push(j);
    }
    if(rows.some(r=>!isZero(r[0])&&isZero(r[1])&&isZero(r[2])))return 'linear';
    // The symmetric bilinear form polarizes the remaining squared-norm equation.
    // A homogeneous parameter triple q stands for (q1/q0,q2/q0).
    const evalR=(r,q)=>add(mul(r[0],q[0]),add(mul(r[1],q[1]),mul(r[2],q[2])));
    const form=(x,y)=>{const u=evalR(U,x),v=evalR(V,x),s=evalR(U,y),t=evalR(V,y);
      return sub(add(scale(2,mul(C,mul(u,s))),scale(2,mul(A,mul(v,t)))),
        add(mul(T,add(mul(u,t),mul(v,s))),mul(G,add(mul(evalR(z[0],x),y[0]),mul(evalR(z[0],y),x[0])))));};
    const reject=q=>{if(isZero(q[0]))throw Error('zero common denominator');for(const a of active){if(isZero(q[a]))return 'zero';
      if(pal.some(p=>eq(q[a],mul(p,q[0]))))return 'old-is-fresh';}if(active.length===2&&eq(q[1],q[2]))return 'fresh-collision';return 'survivor';};
    if(pivot.length===active.length){
      const q=[one,zero,zero];
      for(let k=0;k<pivot.length;k++){const j=pivot[k],r=rows[k],d=r[j],old=q[0];for(let i=0;i<3;i++)q[i]=mul(d,q[i]);q[j]=neg(mul(r[0],old));}
      if(!isZero(form(q,q)))return 'norm';return reject(q);
    }
    // Six hexagonal profiles leave one free variable. The real roots of their
    // univariate norm equation force a fresh hue to equal an old one.
    if(hept||pivot.length!==1||active.length!==2)return 'singular:'+code;
    const j=pivot[0],other=3-j,r=rows[0],b=[r[j],zero,zero],t=[zero,zero,zero];b[j]=neg(r[0]);t[j]=neg(r[other]);t[other]=r[j];
    const B=scale(2,form(b,t))[0],A2=form(t,t)[0],C0=form(b,b)[0];
    if(A2===0n&&B===0n)return C0?'constant':'rank:'+code;
    const rootAt=(n,d)=>reject(b.map((v,i)=>add(scale(d,v),scale(n,t[i]))));
    if(!A2)return (B?rootAt(-C0,B):'quadratic-flat');
    const disc=B*B-4n*A2*C0;
    if(disc<0n)return 'negative-discriminant';
    let k=disc>0n?disc:0n;
    if(k>0n)for(;;){const y=(k+disc/k)/2n;if(y>=k)break;k=y;}
    if(k*k!==disc)return 'nonsquare:'+code;
    return [rootAt(-B+k,2n*A2),rootAt(-B-k,2n*A2)].sort().join('/');
  };
}

const modelPath=new URL('../../models.tsv',import.meta.url);
const rows=readFileSync(modelPath,'utf8').trim().split(/\r?\n/).map(l=>l.split(/\s+/));
const result=[];
for(const [mode,id,count] of [['hex',5471,4**7],['hept',5483,5**7]]) {
  const check=buildRoot(rows[id][3],mode);
  const hist={};
  for(let word=0;word<count;word++) {
    const rejection=check(word);
    assert.ok(['no-diameter','centroid','linear','norm','zero','old-is-fresh',
      'old-is-fresh/old-is-fresh','fresh-collision','negative-discriminant'].includes(rejection),rejection);
    hist[rejection]=(hist[rejection]??0)+1;
  }
  result.push({mode,id,count,hist});
}
const expected=new URL('exceptional-single-site.json',import.meta.url);
assert.deepEqual(result,JSON.parse(readFileSync(expected,'utf8')));
console.log(JSON.stringify(result,null,2));
