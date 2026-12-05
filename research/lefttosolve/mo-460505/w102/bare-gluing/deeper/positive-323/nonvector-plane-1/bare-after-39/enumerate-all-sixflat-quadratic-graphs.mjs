import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';

// Every kernel of a surjection from the anchor span H to the three-dimensional
// parameter space occurs once as the row space of this RREF projection.
export function enumerateSixQuotients(){
  const all=[];
  for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<6;k++){
    const piv=[i,j,k],non=[0,1,2,3,4,5].filter(x=>!piv.includes(x)),free=[];
    for(let a=0;a<3;a++)for(const b of non)if(b>piv[a])free.push([a,b]);
    for(let z=0;z<3**free.length;z++){
      const M=Array.from({length:3},(_,a)=>Array.from({length:6},(_,b)=>Number(b===piv[a])));
      let n=z;
      for(const [a,b]of free){
        M[a][b]=n%3;
        n=(n/3)|0;
      }all.push({piv,non,M});
    }
  }
  if(all.length!==33880)throw Error(String(all.length));
  return all;
}

// Convert physical ternary points into coordinates on H. An anchored graph
// has no constant term, so its polynomial values are linear in nine coefficients.
export function quadraticSetup(A,B,physicalBasis){
  const basis=physicalBasis,N=3**basis.length,pts=[0];
  for(const b of basis){
    const n=pts.length;
    for(let d=1;d<=2;d++)for(let i=0;i<n;i++)pts.push(A.plus(pts[i],d===1?b:A.neg[b]));
  }
  if(pts.length!==N||new Set(pts).size!==N)throw Error('Basis invalid');
  const digits=Array.from({length:N},(_,i)=>basis.map((_,b)=>Math.floor(i/3**b)%3));
  const C=B.map(x=>digits[pts.indexOf(x)]);
  if(C.some(x=>!x))throw Error('anchor outside span');
  const fts=Array.from({length:27},(_,p)=>{
    const a=p%3,b=Math.floor(p/3)%3,c=Math.floor(p/9);
    return[a,b,c,a*a%3,a*b%3,a*c%3,b*b%3,b*c%3,c*c%3];
  });
  const index3=x=>x[0]+3*x[1]+9*x[2];
  return {A,B,basis,pts,digits,C,fts,index3};
}

// Simultaneous interpolation of all three dependent coordinates. Inconsistent
// anchor equations or colliding projected anchors eliminate an entire quotient.
export function quadraticFit(ctx,Q){
  const {C,fts,index3}=ctx,{M,piv,non}=Q;
  const records=C.map(v=>{
    const x=M.map(row=>row.reduce((a,n,i)=>a+n*v[i],0)%3);
    return [index3(x),...non.map(j=>v[j])];
  });
  if(new Set(records.map(x=>x[0])).size!==records.length)return {end:'collision'};
  const eq=records.map(([x,...y])=>[...fts[x],...y]),p=[],fr=[];
  for(let i=0;i<9;i++){
    const k=eq.findIndex((x,r)=>r>=p.length&&x[i]!==0);
    if(k<0){
      fr.push(i);
      continue;
    }
    const r=p.length;
    p.push(i);
    [eq[r],eq[k]]=[eq[k],eq[r]];
    const n=eq[r][i];
    eq[r]=eq[r].map(v=>v*n%3);
    for(let j=0;j<eq.length;j++)if(j!==r&&eq[j][i]){
      const n=eq[j][i];
      eq[j]=eq[j].map((v,t)=>(v+(3-n)*eq[r][t])%3);
    }
  }
  if(eq.slice(p.length).some(row=>row.slice(9).some(x=>x)))return {end:'inconsistent'};
  return {p,fr,eq:eq.slice(0,p.length),records};
}

// For each of the 27 graph arguments, express its value as an affine function
// of the remaining free vector coefficients. The second table decodes physical points.
export function quadraticTable(ctx,Q,fit){
  const {A,fts,index3,pts}=ctx,{p,fr,eq}=fit,{piv,non,M}=Q,coeffs=[],introduce=[];
  for(let x=0;x<27;x++){
    const m=fts[x];
    let y0=[0,0,0],free=fr.map(i=>m[i]);
    for(let j=0;j<p.length;j++)if(m[p[j]]){
      const v=m[p[j]],r=eq[j];
      for(let b=0;b<3;b++)y0[b]+=v*r[9+b];
      for(let b=0;b<fr.length;b++)free[b]+=(3-v)*r[fr[b]];
    }coeffs.push([index3(y0.map(z=>z%3)),...free.map(z=>z%3)]);
    const line=[];
    for(let y=0;y<27;y++){
      const v=[0,0,0,0,0,0],xd=[x%3,Math.floor(x/3)%3,Math.floor(x/9)],yd=[y%3,Math.floor(y/3)%3,Math.floor(y/9)];
      for(let j=0;j<3;j++)v[non[j]]=yd[j];
      for(let j=0;j<3;j++)v[piv[j]]=(xd[j]+non.reduce((s,k)=>s+2*M[j][k]*v[k],0))%3;
      line.push(pts[v.reduce((s,n,i)=>s+n*3**i,0)]);
    }introduce.push(line);
  }
  return {coeffs,introduce};
}

export function classifyHQuadratics(ctx,Q,fit,T,physical,optional,original){
  const {A,B}=ctx,{coeffs,introduce}=T;
  const fields=Array.from({length:27},(_,n)=>[0,n,A.neg[n]]),anchorSet=new Set(B),points=new Int16Array(27);
  let total=0,ext=0,nonpeer=0,wrong=0,excess=0;
  const survivors=[],stamp=new Int32Array(2187),freq=new Uint8Array(2187);
  for(let code=0;code<27**fit.fr.length;code++){
    let m=code;
    const rnd=fit.fr.map(()=>{
      const t=m%27;
      m=Math.floor(m/27);
      return fields[t];
    });
    total++;
    for(let i=0;i<27;i++){
      const [a,...s]=coeffs[i];
      let y=a;
      for(let j=0;j<s.length;j++)y=A.plus(y,rnd[j][s[j]]);
      points[i]=introduce[i][y];
      stamp[points[i]]=total;
    }
    if(points.some(p=>physical[p]===2)){
      ext++;
      continue;
    }
    let join=false;
    for(let i=1;i<27&&!join;i++)for(let j=0;j<i;j++){
      const p=points[i],q=points[j],D=original.get(A.axis(p,q));
      if(D!==undefined&&stamp[A.minus(D,A.plus(p,q))]!==total){
        join=true;
        break;
      }
    }
    if(join){
      wrong++;
      continue;
    }
    if(points.some(p=>!anchorSet.has(p)&&!optional.has(p))){
      nonpeer++;
      continue;
    }freq.fill(0);
    for(let i=1;i<27&&!join;i++)for(let j=0;j<i;j++)if(++freq[A.axis(points[i],points[j])]>3){
      join=true;
      break;
    }
    if(join||freq.includes(2)){
      excess++;
      continue;
    }survivors.push([code,[...points].sort((a,b)=>a-b)]);
  }
  return [total,ext,wrong,nonpeer,excess,survivors];
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const [dir,out]=process.argv.slice(2);
  if(!dir||!out)throw Error('Expected STUDY_DIR and output JSON path');
  const p=prepare(), h=quadraticSetup(p.A,p.base,[11,243,322,416,892,901]);
  const domain=JSON.parse(readFileSync(join(dir,'sixflat-point-domain-1.json')));
  const optional=new Set(domain.results.filter(row=>!row[1]).map(row=>row[0]));
  const tests=[], ranks={},totals=Array(6).fill(0);
  const quotients=enumerateSixQuotients();
  quotients.forEach((q,index)=>{
    const f=quadraticFit(h,q),key=f.end||f.p.length;
    ranks[key]=(ranks[key]||0)+1;
    if(f.end)return;
    const t=classifyHQuadratics(h,q,f,quadraticTable(h,q,f),p.row,optional,p.initial);
    tests.push([index,f.p.length,...t]);
    for(let i=0;i<6;i++)totals[i]+=i===5?t[i].length:t[i];
  });
  writeFileSync(out,JSON.stringify({ranks,totals,nonempty_interpolations:tests})+'\n');
}
