import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {quadraticSetup} from './enumerate-all-sixflat-quadratic-graphs.mjs';
import {anchorRequirements} from './enumerate-all-ambient-quadratic-graphs.mjs';
import {veroneseData} from './classify-aperiodic-rank-seven-quadratic-images.mjs';

export function quadraticShapeForKernel(c,u,v){
  const {digit,plus,minus,pow,neg,points}=c,lead=x=>{
    let j=0;
    while(!digit(x,j))j++;
    return j;
  },i=lead(u),j=lead(v);
  if(i>=j||digit(u,j)||digit(u,i)!==1||digit(v,j)!==1)throw Error('Bad row reduction');
  const ru=[0,neg[u],u],rv=[0,neg[v],v];
  return points.map(x=>plus(plus(x,ru[digit(x,i)]),rv[digit(x,j)]));
}

export function equalSumGroups(A,pts){
  const d=new Map();
  for(let i=2;i<pts.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
    const s=A.plus(A.plus(pts[i],pts[j]),pts[k]);
    if(!d.has(s))d.set(s,[]);
    d.get(s).push([k,j,i]);
  }
  const out=[];
  for(const [s,g]of d)if(g.length>=3)for(let i=2;i<g.length;i++)for(let j=1;j<i;j++)if(!g[i].some(x=>g[j].includes(x)))for(let k=0;k<j;k++){
    if(g[k].some(x=>g[i].includes(x)||g[j].includes(x)))continue;
    out.push([s,g[k],g[j],g[i]]);
  }
  return out;
}

export function parameterStabilizers(c,reps){
  const {points,plus,minus,neg,digit,N}=c;
  const levels=reps.map(([u,v])=>new Set([0,u,v,neg[u],neg[v],plus(u,v),minus(u,v),minus(v,u),neg[plus(u,v)]])),out=reps.map(()=>[]);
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
      const cf0=[...coeff0,...quad],matches=reps.map(([u,v],k)=>levels[k].has(evalVec(v,cf0)));
      if(!matches.some(Boolean))continue;
      for(let t=0;t<27;t++){
        const shifted=U.map(x=>neg[minus(points[plus(t,x)],points[minus(t,x)])]),cf=[...shifted,...quad];
        for(let k=0;k<reps.length;k++)if(matches[k]&&levels[k].has(evalVec(reps[k][0],cf)))out[k].push(perm.map(x=>plus(x,t)));
      }
    }
  }
  return out;
}

export function inequivalentAnchorMaps(groups,autos){
  const ords=[[0,1,2],[1,2,0],[2,0,1],[0,2,1],[2,1,0],[1,0,2]];
  const encTrip=(t)=>{
    const s=t.slice().sort((a,b)=>a-b);
    return s[0]+27*s[1]+729*s[2];
  };
  const groupKey=(g)=>{
    const s=g.map(encTrip).sort((a,b)=>a-b);
    return s[0]+19683*s[1]+19683**2*s[2];
  };
  const encountered=new Set(),seen=new Set(),out=[];
  for(const row of groups){
    const tuples=row.slice(1),gk=groupKey(tuples);
    if(encountered.has(gk))continue;
    const stab=[];
    for(const perm of autos){
      const key=groupKey(tuples.map(t=>t.map(i=>perm[i])));
      encountered.add(key);
      if(key===gk)stab.push(perm);
    }
    for(const order of ords){
      const sets=order.map(i=>tuples[i]);
      for(const a of ords)for(const b of ords)for(const c of ords){
        const v=[sets[0][a[0]],sets[2][c[0]],sets[1][b[0]],sets[0][a[1]],sets[0][a[2]],sets[2][c[1]],sets[1][b[1]],sets[1][b[2]],sets[2][c[2]]];
        const e=x=>x.reduce((s,a)=>s*27+a,0),key=e(v);
        if(seen.has(key))continue;
        out.push(v);
        for(const p of stab)seen.add(e(v.map(i=>p[i])));
      }
    }
  }
  if(encountered.size!==groups.length)throw Error('Wrong configuration orbits');
  return out;
}

export function screenRootedShape(ctx,phys,P,maps,physicalExt,pointDomain,start=0,stop=maps.length){
  const {N,plus,minus,neg,sign}=ctx,{A,B,pts:flat}=phys;
  const records=phys.orig;
  const chart=new Int32Array(N),tag=new Int32Array(N),tagP=new Uint8Array(N),bpair=[],image=new Int32Array(2187),inH=new Uint8Array(2187);
  flat.forEach(x=>inH[x]=1);
  P.forEach(x=>tagP[x]=1);
  const free=[];
  for(let x=0;x<2187;x++)if(!inH[x])free.push(x);
  const init=new Int16Array(2187).fill(-1);
  for(const [d,t] of records)init[d]=t;
  const needs=anchorRequirements(B,A,records),dups=new Map(),forced=new Map();
  for(let i=1;i<27;i++)for(let j=0;j<i;j++){
    const d=sign[minus(P[i],P[j])];
    if(!dups.has(d))dups.set(d,[]);
    dups.get(d).push([i,j]);
  }
  for(const [d,rows] of dups)if(rows.length===3){
    const top=rows.map(([i,j])=>minus(P[i],P[j])===d?P[i]:P[j]),s=plus(plus(top[0],top[1]),top[2]);
    for(let i=1;i<3;i++)for(let j=0;j<i;j++)forced.set(sign[minus(top[i],top[j])],s);
  }
  for(let i=1;i<9;i++)for(let j=0;j<i;j++){
    const t=records.get(A.axis(B[i],B[j]));
    if(t!==undefined){
      const z=B.indexOf(A.minus(t,A.plus(B[i],B[j])));
      if(z<0)throw Error('Unclosed marked anchors');
      bpair.push([i,j,z]);
    }
  }
  const totals={root_maps:0,shape_line_conflict:0,dependent_anchors:0,anchor_rank_six:0,ambient_presentations:0,wrong_known_anchor_join:0,wrong_other_known_join:0,exterior:0,survivors:0},hits=[],table=new Uint16Array(729),g=new Uint16Array(27),outside=new Uint8Array(27),pt=new Uint16Array(27);
  let stamp=0;
  const roots=[];
  for(let ri=start;ri<stop;ri++){
    const map=maps[ri],p0=P[map[0]];
    totals.root_maps++;
    let bad=false;
    for(const [i,j,z]of bpair){
      const a=P[map[i]],b=P[map[j]],d=sign[minus(a,b)],s=plus(plus(a,b),P[map[z]]);
      if(forced.has(d)&&forced.get(d)!==s){
        bad=true;
        break;
      }
      for(const [i,j]of dups.get(d))if(!tagP[minus(s,plus(P[i],P[j]))]){
        bad=true;
        break;
      }
      if(bad)break;
    }
    if(bad){
      totals.shape_line_conflict++;
      continue;
    }  table[0]=0;
    const epoch=ri+1;
    tag[0]=epoch;
    chart[0]=0;
    let n=1;
    for(let j=1;j<=6;j++){
      const d=minus(P[map[j]],p0);
      if(tag[d]===epoch){
        bad=true;
        break;
      }
      for(let b=1;b<=2;b++)for(let k=0;k<n;k++){
        const x=plus(table[k],b===1?d:neg[d]),q=k+b*n;
        table[q]=x;
        chart[x]=q;
        tag[x]=epoch;
      }n*=3;
    }
    if(bad){
      totals.dependent_anchors++;
      continue;
    }totals.anchor_rank_six++;
    const pivot=P.find(x=>tag[minus(x,p0)]!==epoch);
    if(pivot===undefined)throw Error('Seven-dimensional quotient required');
    const third=minus(pivot,p0);
    for(let i=0;i<27;i++){
      const x=minus(P[i],p0);
      let b=0,y=x;
      if(tag[y]!==epoch){
        b=1;
        y=minus(x,third);
        if(tag[y]!==epoch){
          b=2;
          y=plus(x,third);
        }
      }
      if(tag[y]!==epoch)throw Error('Outside chosen 7-frame');
      g[i]=flat[chart[y]];
      outside[i]=b;
    }
    if(map.some((id,i)=>outside[id]||g[id]!==B[i]))throw Error('Incorrect affine anchor embedding');
    const sites=Array.from({length:27},(_,i)=>i).filter(i=>!map.includes(i));
    let amb=0,aj=0,oj=0,ext=0,live=0;
    for(const e of free){
      stamp++;
      amb++;
      for(let i=0;i<27;i++){
        const p=outside[i]===0?g[i]:A.plus(g[i],outside[i]===1?e:A.neg[e]);
        pt[i]=p;
        image[p]=stamp;
      }
      let fail=false;
      for(const i of sites){
        for(const z of needs[pt[i]])if(image[z]!==stamp){
          fail=true;
          break;
        }
        if(fail)break;
      }
      if(fail){
        aj++;
        continue;
      }
      for(let i=1;i<27&&!fail;i++)for(let j=0;j<i;j++){
        const a=pt[i],b=pt[j],t=init[A.axis(a,b)];
        if(t>=0&&image[A.minus(t,A.plus(a,b))]!==stamp){
          fail=true;
          break;
        }
      }
      if(fail){
        oj++;
        continue;
      }
      if(pt.some(p=>physicalExt[p]===2)){
        ext++;
        continue;
      }live++;
      hits.push({root:ri,map,e,points:[...pt].sort((a,b)=>a-b)});
    }  totals.ambient_presentations+=amb;
    totals.wrong_known_anchor_join+=aj;
    totals.wrong_other_known_join+=oj;
    totals.exterior+=ext;
    totals.survivors+=live;
    roots.push([ri,amb,aj,oj,ext,live]);
  }
  return {start,stop,totals,hits,roots};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [which,from,to,out]=process.argv.slice(2),id=Number(which),lo=Number(from),hi=Number(to);
 if(!out||![0,1,2].includes(id)||!Number.isInteger(lo)||!Number.isInteger(hi))throw Error('Expected ORBIT START STOP OUTPUT');
 const reps=[[85,837],[982,513],[982,6831]],ctx=veroneseData(),geom=prepare();
 const phys=quadraticSetup(geom.A,geom.base,[11,243,322,416,892,901]);phys.orig=geom.initial;
 const P=quadraticShapeForKernel(ctx,...reps[id]),g=equalSumGroups(ctx,P),autos=parameterStabilizers(ctx,[reps[id]])[0];
 const maps=inequivalentAnchorMaps(g,autos);if(lo<0||hi>maps.length||lo>=hi)throw Error('Invalid root range '+maps.length);
 writeFileSync(out,JSON.stringify(screenRootedShape(ctx,phys,P,maps,geom.row,null,lo,hi))+'\n');
}
