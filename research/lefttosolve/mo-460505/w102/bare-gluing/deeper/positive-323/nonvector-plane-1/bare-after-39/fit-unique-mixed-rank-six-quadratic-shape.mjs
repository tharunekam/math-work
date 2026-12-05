import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {quadraticSetup} from './enumerate-all-sixflat-quadratic-graphs.mjs';
import {anchorRequirements} from './enumerate-all-ambient-quadratic-graphs.mjs';
import {veroneseData} from './classify-aperiodic-rank-seven-quadratic-images.mjs';
import {equalSumGroups,inequivalentAnchorMaps} from './fit-all-three-mixed-quadratic-shapes.mjs';
import {checkVeroneseKernel} from './classify-rank-six-veronese-kernels.mjs';
export function parameterKernelStabilizers(c,reps){
  const {points,plus,minus,neg,digit,N}=c;
  const levels=reps.map(rows=>{
    let g=[0];
    for(const r of rows){
      const a=g.slice();
      for(const x of a)g.push(plus(x,r),minus(x,r));
    }
    return new Set(g);
  }),out=reps.map(()=>[]);
  const evalVec=(vec,coeff)=>{
    let a=0;
    for(let i=0;i<9;i++){
      const x=digit(vec,i);
      if(x)a=plus(a,x===1?coeff[i]:neg[coeff[i]]);
    }
    return a;
  };
  const basis=[1,3,9],linear=(x,U)=>{
    let a=0;
    for(let i=0;i<3;i++){
      const n=digit(x,i);
      if(n)a=plus(a,n===1?U[i]:neg[U[i]]);
    }
    return a;
  };
  for(let a=1;a<27;a++)for(let b=1;b<27;b++){
    const span=new Set([0,a,b,neg[a],neg[b],plus(a,b),minus(a,b),minus(b,a),neg[plus(a,b)]]);
    if(span.size!==9)continue;
    for(let z=1;z<27;z++)if(!span.has(z)){
      const U=[a,b,z],perm=Array.from({length:27},(_,x)=>linear(x,U));
      const coeff0=U.map(x=>neg[minus(points[x],points[neg[x]])]),quad=[];
      for(let i=0;i<3;i++)for(let j=i;j<3;j++)quad.push(i===j?neg[plus(points[U[i]],points[neg[U[i]]])]:minus(minus(points[plus(U[i],U[j])],points[U[i]]),points[U[j]]));
      const cf0=[...coeff0,...quad],matches=reps.map((rs,k)=>rs.filter(v=>v%27===0).every(v=>levels[k].has(evalVec(v,cf0))));
      if(!matches.some(Boolean))continue;
      for(let t=0;t<27;t++){
        const shifted=U.map(x=>neg[minus(points[plus(t,x)],points[minus(t,x)])]),cf=[...shifted,...quad];
        for(let k=0;k<reps.length;k++)if(matches[k]&&reps[k].filter(v=>v%27!==0).every(v=>levels[k].has(evalVec(v,cf))))out[k].push(perm.map(x=>plus(x,t)));
      }
    }
  }
  return out;
}

export function fitRankSixShape(c,phys,P,maps,from,to){
  const {plus,minus,neg,sign,N}=c,{A,B,pts}=phys,original=phys.orig,isos=new Uint16Array(729),tags=new Int32Array(N),coords=new Uint16Array(N),rows=new Map(),forced=new Map(),known=[],all=new Set(P),totals={maps:0,conflicting_geometric_line:0,dependent_anchors:0,physical_presentations:0,wrong_anchor_join:0,wrong_other_known_join:0,exterior:0,survivors:0},hits=[],pass=[];
  for(let j=1;j<27;j++)for(let i=0;i<j;i++){
    const d=sign[minus(P[j],P[i])];
    if(!rows.has(d))rows.set(d,[]);
    rows.get(d).push([i,j]);
  }
  for(const [d,edges]of rows)if(edges.length===3){
    const top=edges.map(([i,j])=>minus(P[i],P[j])===d?P[i]:P[j]),t=plus(plus(top[0],top[1]),top[2]);
    for(let i=1;i<3;i++)for(let j=0;j<i;j++){
      const k=sign[minus(top[i],top[j])];
      if(forced.has(k)&&forced.get(k)!==t)throw Error('Conflicting intrinsic geometry');
      forced.set(k,t);
    }
  }
  for(let j=1;j<9;j++)for(let i=0;i<j;i++){
    const t=original.get(A.axis(B[i],B[j]));
    if(t!==undefined){
      const z=B.indexOf(A.minus(t,A.plus(B[i],B[j])));
      if(z<0)throw Error('Anchors not closed under known joins');
      known.push([i,j,z]);
    }
  }
  const need=anchorRequirements(B,A,original),image=new Int32Array(2187),native=new Int16Array(2187).fill(-1);
  for(const [d,t]of original)native[d]=t;
  for(let ri=from;ri<to;ri++){
    const map=maps[ri],orig=P[map[0]],tag=ri+1;
    totals.maps++;
    let bad=false;
    for(const [i,j,z]of known){
      const a=P[map[i]],b=P[map[j]],d=sign[minus(a,b)],t=plus(plus(a,b),P[map[z]]);
      if(forced.has(d)&&forced.get(d)!==t){
        bad=true;
        break;
      }
      for(const [a,b]of rows.get(d))if(!all.has(minus(t,plus(P[a],P[b])))){
        bad=true;
        break;
      }
      if(bad)break;
    }
    if(bad){
      totals.conflicting_geometric_line++;
      continue;
    }  isos[0]=0;
    coords[0]=0;
    tags[0]=tag;
    let n=1;
    for(let i=1;i<=6;i++){
      const x=minus(P[map[i]],orig);
      if(tags[x]===tag){
        bad=true;
        break;
      }
      for(let a=1;a<=2;a++)for(let j=0;j<n;j++){
        const y=plus(isos[j],a===1?x:neg[x]),k=j+n*a;
        isos[k]=y;
        coords[y]=k;
        tags[y]=tag;
      }n*=3;
    }
    if(bad){
      totals.dependent_anchors++;
      continue;
    }
    const S=P.map(x=>{
      const d=minus(x,orig);
      if(tags[d]!==tag)throw Error('Shape not in six-flat');
      return pts[coords[d]];
    });
    if(map.some((v,j)=>S[v]!==B[j]))throw Error('Wrong rank-six chart');
    totals.physical_presentations++;
    for(const x of S)image[x]=tag;
    for(const x of S){
      for(const z of need[x])if(image[z]!==tag){
        bad=true;
        break;
      }
      if(bad)break;
    }
    if(bad){
      totals.wrong_anchor_join++;
      continue;
    }
    for(let j=1;j<27&&!bad;j++)for(let i=0;i<j;i++){
      const t=native[A.axis(S[i],S[j])];
      if(t>=0&&image[A.minus(t,A.plus(S[i],S[j]))]!==tag){
        bad=true;
        break;
      }
    }
    if(bad){
      totals.wrong_other_known_join++;
      pass.push(ri);
      continue;
    }
    if(S.some(x=>phys.row[x]===2)){
      totals.exterior++;
      continue;
    }totals.survivors++;
    hits.push([ri,map,S]);
  }
  return {from,to,totals,anchor_pass_full_fail:pass,hits};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [out]=process.argv.slice(2);if(!out)throw Error('Expected OUTPUT');
  const c=veroneseData(),geom=prepare(),phys=quadraticSetup(geom.A,geom.base,[11,243,322,416,892,901]);phys.orig=geom.initial;phys.row=geom.row;
  const K=[7291,27,2268],P=checkVeroneseKernel(c,K).points,g=equalSumGroups(c,P),automorphisms=parameterKernelStabilizers(c,[K])[0];
  if(g.length!==3120||automorphisms.length!==24)throw Error('Wrong shape automorphism or incidence data');
  const maps=inequivalentAnchorMaps(g,automorphisms);if(maps.length!==171288)throw Error('Wrong anchor-map count');
  writeFileSync(out,JSON.stringify(fitRankSixShape(c,phys,P,maps,0,maps.length))+'\n');
}
