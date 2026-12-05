import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {veroneseData} from './classify-aperiodic-rank-seven-quadratic-images.mjs';

// A three-dimensional Veronese kernel meets the six-dimensional pure-quadratic
// subspace in a space of dimension 3-p. Fix its p-dimensional horizontal image
// by a change of input basis. Parametrize lifts by maps into six dimensions modulo
// that pure subspace, gauge away source translations, then act by its stabilizer.
export function ternaryVectorSpace(n){
  const pow=Array.from({length:n+1},(_,i)=>3**i),b=243,addTable=new Uint8Array(b*b);
  for(let i=0;i<b;i++)for(let j=0;j<b;j++)addTable[i*b+j]=(i+j)%3+3*addTable[(i/3|0)*b+(j/3|0)];
  const add=(x,y)=>{
    let z=0,k=1;
    while(x||y){
      z+=k*addTable[x%b*b+y%b];
      x=x/b|0;
      y=y/b|0;
      k*=b;
    }
    return z;
  },neg=x=>add(x,x),sub=(x,y)=>add(x,neg(y)),get=(x,i)=>Math.floor(x/pow[i])%3;
  function reduce(a,rows,piv){
    for(let i=0;i<rows.length;i++){
      const t=get(a,piv[i]);
      if(t)a=add(a,t===2?rows[i]:neg(rows[i]));
    }
    return a;
  }
  function rref(vecs){
    const rows=vecs.slice(),piv=[];
    for(let j=0;j<n;j++){
      let k=piv.length;
      while(k<rows.length&&!get(rows[k],j))k++;
      if(k===rows.length)continue;
      const h=piv.length;
      [rows[h],rows[k]]=[rows[k],rows[h]];
      if(get(rows[h],j)===2)rows[h]=neg(rows[h]);
      for(let i=0;i<rows.length;i++)if(i!==h){
        const t=get(rows[i],j);
        if(t)rows[i]=add(rows[i],t===1?neg(rows[h]):rows[h]);
      }piv.push(j);
    }rows.length=piv.length;
    const free=Array.from({length:n},(_,i)=>i).filter(i=>!piv.includes(i));
    const compact=x=>{
      const y=reduce(x,rows,piv);
      return free.reduce((t,j,i)=>t+get(y,j)*3**i,0);
    },expand=x=>free.reduce((t,j,i)=>t+get(x,i)*pow[j],0);
    return {rows,piv,free,compact,expand};
  }
  return {n,add,neg,sub,get,pow,rref,reduce};
}

export function horizontalGroup(C,p,all){
  const g=[],basis=[1,3,9],W=ternaryVectorSpace(6);
  let mats=[];
  if(!all&&p===3)mats=[[3,1,9],[1,9,3],[2,3,9],[4,3,9]];
  else for(let a=1;a<27;a++)for(let b=1;b<27;b++){
    const span=new Set([0,a,b,C.neg[a],C.neg[b],C.plus(a,b),C.minus(a,b),C.minus(b,a),C.neg[C.plus(a,b)]]);
    if(span.size!==9)continue;
    for(let c=1;c<27;c++)if(!span.has(c)&&[a,b,c].slice(0,p).every(x=>x<3**p))mats.push([a,b,c]);
  }
  const sq=x=>C.points[x]/27|0;
  for(const M of mats){
    const act=new Uint8Array(27);
    for(let x=1;x<27;x++){
      let j=0;
      while(!C.digit(x,j))j++;
      act[x]=C.plus(act[x-3**j],M[j]);
    }
    const inv=basis.slice(0,p).map(x=>act.indexOf(x));
    if(inv.some(i=>i<0||i>=3**p))throw Error('Invalid horizontal invertibility');
    const cols=[];
    for(let i=0;i<3;i++)for(let j=i;j<3;j++)cols.push(i===j?sq(M[i]):W.sub(W.sub(sq(C.plus(M[i],M[j])),sq(M[i])),sq(M[j])));
    const aw=new Uint16Array(729);
    for(let k=1;k<729;k++){
      let j=0;
      while(!W.get(k,j))j++;
      aw[k]=W.add(aw[k-3**j],cols[j]);
    }g.push({M,aw,inv});
  }
  return g;
}

export function pureSubspaceOrbits(C,p,GL){
  const W=ternaryVectorSpace(6),q=3-p,rows=[];
  if(q===0)return [{rows:[],size:1,stabilizer:GL}];
  if(q===1){
    for(let a=1;a<729;a++){
      let l=0;
      while(!W.get(a,l))l++;
      if(W.get(a,l)===1)rows.push([a]);
    }
  }else if(q===2){
    for(let i=0;i<5;i++)for(let j=i+1;j<6;j++){
      const U=[],V=[];
      for(let a=1;a<729;a++)if(a%W.pow[i+1]===W.pow[i]&&!W.get(a,j))U.push(a);
      for(let b=1;b<729;b++)if(b%W.pow[j+1]===W.pow[j])V.push(b);
      for(const a of U)for(const b of V)rows.push([a,b]);
    }
  }
  const key=xs=>xs.reduce((s,n)=>s*729+n,0),set=new Set(),out=[];
  for(const r of rows){
    const k=key(r);
    if(set.has(k))continue;
    const seen=new Set(),st=[];
    for(const g of GL){
      const id=key(W.rref(r.map(x=>g.aw[x])).rows);
      seen.add(id);
      set.add(id);
      if(id===k)st.push(g);
    }
    if(seen.size*st.length!==GL.length)throw Error('Pure orbit mass');
    out.push({rows:r,size:seen.size,stabilizer:st});
  }
  if(set.size!==rows.length)throw Error('Missing pure quotient');
  return out;
}

export function extensionOrbits(C,p,o,observe){
  const W=ternaryVectorSpace(6),pure=W.rref(o.rows),w=pure.free.length,q=3-p,m=w*p,X=ternaryVectorSpace(m),U=3**p,block=3**w,sq=x=>C.points[x]/27|0;
  const tau=[];
  for(const t of [1,3,9]){
    let col=0;
    for(let a=0;a<p;a++){
      const u=3**a,y=W.sub(W.sub(sq(C.plus(t,u)),sq(t)),sq(u));
      col+=pure.compact(y)*block**a;
    }tau.push(col);
  }
  const norm=X.rref(tau),r=norm.free.length,F=ternaryVectorSpace(r),N=F.pow[r],transforms=[];
  function decode(x){
    const data=norm.expand(x);
    return Array.from({length:p},(_,a)=>pure.expand(Math.floor(data/block**a)%block));
  }
  for(const g of o.stabilizer){
    const transformed=[];
    for(let i=0;i<r;i++){
      const row=decode(F.pow[i]);
      let enc=0;
      for(let a=0;a<p;a++){
        const h=g.inv[a];
        let y=0;
        for(let b=0;b<p;b++){
          const t=C.digit(h,b);
          if(t)y=W.add(y,t===1?row[b]:W.neg(row[b]));
        }enc+=pure.compact(g.aw[y])*block**a;
      }transformed.push(norm.compact(enc));
    }
    const size=Math.ceil(r/5),tables=[];
    for(let b=0;b<size;b++){
      const d=Math.min(5,r-5*b),tab=new Int32Array(3**d);
      for(let x=1;x<tab.length;x++){
        let j=0;
        while(!F.get(x,j))j++;
        tab[x]=F.add(tab[x-3**j],transformed[5*b+j]);
      }tables.push(tab);
    }transforms.push(tables);
  }
  const mask=new Uint8Array(N),out=[],codes=[];
  let mass=0;
  const tsize=27**0*3**norm.piv.length;
  for(let k=0;k<N;k++){
    if(mask[k])continue;
    const queue=[k];
    mask[k]=1;
    for(let pos=0;pos<queue.length;pos++){
      const x=queue[pos];
      for(const Ts of transforms){
        let z=0,y=x;
        for(let i=0;i<Ts.length;i++){
          z=F.add(z,Ts[i][y%243]);
          y=y/243|0;
        }
        if(!mask[z]){
          mask[z]=1;
          queue.push(z);
        }
      }
    }
    const count=queue.length*tsize*o.size*(p===3?1:13),rows=decode(k).map((x,i)=>3**i+27*x).concat(o.rows.map(x=>27*x));
    const R={parameter:k,rank:p,pure:o.rows,mass:count,ambient_kernel:rows};
    out.push(R);
    mass+=count;
    if(observe)observe(R);
  }
  return {rank:p,pure:o.rows,quotient_dim:r,translation_dim:norm.piv.length,orbits:out,mass};
}

export function checkVeroneseKernel(c,row){
  const V=ternaryVectorSpace(9),red=V.rref(row),P=c.points.map(red.compact),W=ternaryVectorSpace(red.free.length);
  if(new Set(P).size!==27)return {end:'noninjective'};
  const image=new Set(P),D=new Map();
  for(let j=1;j<27;j++)for(let i=0;i<j;i++){
    const a=P[j],b=P[i],d=W.sub(a,b),sign=Math.min(d,W.neg(d));
    if(!D.has(sign))D.set(sign,[]);
    const k=D.get(sign);
    k.push(d===sign?a:b);
    if(k.length>3)return {end:'four-equal-differences'};
  }
  const triples=[...D].filter(([,a])=>a.length===3);
  if([...D].some(([,a])=>a.length===2))return {end:'two-equal-differences'};
  const signed=new Map();
  for(const [,s]of triples){
    const t=W.add(W.add(s[0],s[1]),s[2]);
    for(let j=1;j<3;j++)for(let i=0;i<j;i++){
      const delta=W.sub(s[j],s[i]),d=Math.min(delta,W.neg(delta));
      if(signed.has(d)&&signed.get(d)!==t)return {end:'incompatible-geometric-lines'};
      signed.set(d,t);
    }
  }
  for(let j=1;j<27;j++)for(let i=0;i<j;i++){
    const delta=W.sub(P[j],P[i]),d=Math.min(delta,W.neg(delta));
    if(signed.has(d)&&!image.has(W.sub(signed.get(d),W.add(P[j],P[i]))))return {end:'missing-geometric-join'};
  }
  return {end:null,points:P,triple_directions:triples.length};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [pp,out]=process.argv.slice(2),p=Number(pp);if(![1,2,3].includes(p)||!out)throw Error('Expected HORIZONTAL_RANK OUTPUT');
  const c=veroneseData(),group=horizontalGroup(c,p,false),pure=pureSubspaceOrbits(c,p,group),rows=[],classified=[];
  for(const subspace of pure){
    const r=extensionOrbits(c,p,subspace); 
    for(const o of r.orbits){const q=checkVeroneseKernel(c,o.ambient_kernel);rows.push([o.ambient_kernel,o.mass,q.end||'passes']);if(!q.end)classified.push({p,mass:o.mass,rows:o.ambient_kernel,points:q.points,ntrip:q.triple_directions});}
  }
  writeFileSync(out,JSON.stringify({p,rows,classified})+'\n');
}
