'use strict';
const C = require('./explicit-degree16-coefficients.json');

function smoothOrbit(C,p) {
  const mod=x=>(x%p+p)%p, red=x=>Number(BigInt(x)%BigInt(p));
  function pow(x,n){let a=1;while(n){if(n%2)a=mod(a*x);x=mod(x*x);n=Math.floor(n/2);}return a;}
  const inv=x=>{if(!x)throw Error('singular scalar');return pow(x,p-2);};
  const qr=new Set([1,2,4,8,9,13,15,16]), edge=(i,j)=>Number(qr.has((i-j+17)%17));
  const roots=(v)=>Array.from({length:p},(_,i)=>i).filter(i=>mod(i*i)===v);
  function det(M){let a=M.map(x=>x.slice()),t=1;
    for(let j=0;j<a.length;j++){let r=j;while(r<a.length&&!a[r][j])r++;
      if(r===a.length)return 0;if(r!==j){[a[r],a[j]]=[a[j],a[r]];t=mod(-t);}
      const d=a[j][j];t=mod(t*d);const k=inv(d);
      for(let i=j+1;i<a.length;i++){const s=mod(a[i][j]*k);for(let l=j;l<a.length;l++)a[i][l]=mod(a[i][l]-s*a[j][l]);}
    }return t;}
  function audit(d){
    const A=d.map((x,i)=>d.map((_,j)=>i===j?x:edge(i,j))),n=12;
    const P=A.slice(0,n).map(r=>r.slice(0,n)),pd=det(P);if(!pd)throw Error('singular principal pivot');
    const aug=A.slice(0,n).map(r=>r.slice());for(let j=0;j<n;j++){
      let r=j;while(r<n&&!aug[r][j])r++;if(r===n)throw Error('zero pivot');[aug[j],aug[r]]=[aug[r],aug[j]];
      const q=inv(aug[j][j]);for(let l=0;l<17;l++)aug[j][l]=mod(aug[j][l]*q);
      for(let i=0;i<n;i++){if(i===j)continue;const q=aug[i][j];for(let l=0;l<17;l++)aug[i][l]=mod(aug[i][l]-q*aug[j][l]);}
    }
    const K=Array.from({length:17},(_,i)=>Array.from({length:5},(_,j)=>i<12?mod(-aug[i][12+j]):Number(i===12+j)));
    for(let i=0;i<17;i++)for(let j=0;j<5;j++)if(mod(A[i].reduce((s,x,l)=>s+x*K[l][j],0)))throw Error('nonzero Schur complement');
    const jac=[];for(let i=0;i<5;i++)for(let j=i;j<5;j++)jac.push(K.map(row=>mod(row[i]*row[j])));
    const jd=det(jac.map(row=>row.slice(0,15)));if(!jd)throw Error('singular smoothness certificate');
    const signed=jac.map(row=>Array.from({length:9},(_,i)=>i===0?row[0]:mod(row[i]+row[17-i])));
    let sr=0;for(let j=0;j<9;j++){
      let r=sr;while(r<15&&!signed[r][j])r++;if(r===15)continue;
      [signed[sr],signed[r]]=[signed[r],signed[sr]];const q=inv(signed[sr][j]);
      for(let i=sr+1;i<15;i++){const q0=mod(q*signed[i][j]);for(let l=j;l<9;l++)signed[i][l]=mod(signed[i][l]-q0*signed[sr][l]);}sr++;
    }
    if(sr!==9)throw Error('symmetric tangent vector');
    const perm=Array(17).fill(-1),used=Array(17).fill(false);let autos=0;
    function extend(i){if(i===17){autos++;return;}for(let j=0;j<17;j++){
      if(used[j]||d[i]!==d[j])continue;let ok=true;for(let k=0;k<i;k++)if(edge(i,k)!==edge(j,perm[k])){ok=false;break;}
      if(ok){perm[i]=j;used[j]=true;extend(i+1);used[j]=false;}
    }}extend(0);
    if(autos!==2)throw Error('exceptional automorphism count '+autos);
    return {principal12:pd,jacobian15:jd,reflection_subspace_rank:sr,weight_preserving_automorphisms:autos};
  }
  const seen=new Set(),rows=[];
  for(const t of roots(mod(-17))){
    const scalar=q=>mod(mod(red(q[0])+t*red(q[1]))*inv(mod(red(q[2]))));
    for(const w of roots(scalar(C.w2[0]))){
      const coef=k=>mod(scalar(C[k][0])+w*scalar(C[k][1])),f=[0,1,2,3].map(i=>coef('poly'+i)).concat(1);
      const ev=(v,x)=>v.reduceRight((a,b)=>mod(a*x+b),0);
      for(let z=0;z<p;z++){if(ev(f,z))continue;const x=[z],shift=[0,1,2,3].map(i=>coef('shift'+i)),cross=[0,1,2,3].map(i=>coef('cross'+i));
        for(let h=1;h<4;h++)x.push(ev(shift,x.at(-1)));const wr=[coef('origin'),...x,...x.map(v=>ev(cross,v))];
        const distinctWeights=new Set(wr).size;
        const rep=[0,1,2,4,8,3,6,5,7];const d=Array.from({length:17},(_,i)=>wr[rep.indexOf(Math.min(i,17-i))]);
        rows.push({t,w,z,distinctWeights,...audit(d)});
        for(let k=0;k<17;k++)seen.add(d.map((_,i)=>d[(i+k)%17]).join(','));
      }
    }
  }
  if(rows.length!==16||seen.size!==272)throw Error('distinct labelled fits');
  return {p,centred_conjugates:rows,certified_distinct_translates:seen.size,free_coordinates:[15,16]};
}

const primes = [139,607,787,811,1571,1723,1999];
console.log(JSON.stringify(primes.map(p=>smoothOrbit(C,p)),null,2));
