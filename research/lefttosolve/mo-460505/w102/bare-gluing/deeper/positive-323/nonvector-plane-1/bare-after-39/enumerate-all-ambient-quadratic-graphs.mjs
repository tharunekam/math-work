import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {enumerateSixQuotients,quadraticSetup,quadraticFit,quadraticTable} from './enumerate-all-sixflat-quadratic-graphs.mjs';

// Each possible quotient of the ambient seven-space restricts surjectively on H:
// a dimension-two parameter slice has only five nonconstant quadratic monomials,
// while the physical anchors span six dimensions.  The 27 transverse choices are
// encoded by the quotient image of e=3, the fixed point outside H.
export function anchorRequirements(B,A,orig){
  const bset=new Set(B);
  return Array.from({length:2187},(_,x)=>{
    const required=[];
    for(const a of B){
      if(a===x)continue;
      const t=orig.get(A.axis(a,x));
      if(t!==undefined){
        const z=A.minus(t,A.plus(a,x));
        if(!bset.has(z)&&!required.includes(z))required.push(z);
      }
    }
    return required;
  });
}

export function fullQuadraticOptions(ctx,Q,fit,T,physical,original,lift,anchorNeeds){
  const {A,B}=ctx,{coeffs,introduce}=T,k=fit.fr.length,fields=Array.from({length:27},(_,a)=>[0,a,A.neg[a]]);
  const shift=Array.from({length:27},(_,l)=>{
    const v=A.minus(lift,introduce[l][0]);
    return [0,v,A.neg[v]];
  });
  const outside=[];
  for(let u=0;u<3**k;u++){
    const h=Array(k);
    let n=u;
    for(let i=0;i<k;i++){
      h[i]=n%3;
      n=Math.floor(n/3);
    }outside.push(coeffs.map(cf=>h.reduce((s,a,i)=>s+a*cf[i+1],0)%3));
  }
  const counts=[0,0,0,0,0],hit=[],vertex=new Uint16Array(27),points=new Uint16Array(27),stamp=new Int32Array(2187);
  const sites=Array.from({length:27},(_,i)=>i).filter(i=>!fit.records.some(r=>r[0]===i));
  if(sites.length!==18)throw Error('Wrong anchor count');
  const ax=original instanceof Int16Array?original:(()=>{
    const m=new Int16Array(2187).fill(-1);
    for(const [d,t]of original)m[d]=t;
    return m;
  })();
  let counter=0;
  for(let code=0;code<27**k;code++){
    let n=code;
    const rnd=[];
    for(let j=0;j<k;j++){
      rnd.push(fields[n%27]);
      n=Math.floor(n/27);
    }
    for(let i=0;i<27;i++){
      const cf=coeffs[i];
      let y=cf[0];
      for(let j=0;j<k;j++)y=A.plus(y,rnd[j][cf[j+1]]);
      vertex[i]=introduce[i][y];
    }
    for(let u=0;u<outside.length;u++){
      const h=outside[u];
      for(let l=0,last=u?27:1;l<last;l++){
        counter++;
        counts[0]++;
        const off=shift[l];
        for(let i=0;i<27;i++){
          const p=h[i]?A.plus(vertex[i],off[h[i]]):vertex[i];
          points[i]=p;
          stamp[p]=counter;
        }
        let bad=false;
        for(const i of sites){
          for(const z of anchorNeeds[points[i]])if(stamp[z]!==counter){
            bad=true;
            break;
          }
          if(bad)break;
        }
        if(bad){
          counts[1]++;
          continue;
        }
        for(let i=1;i<27&&!bad;i++)for(let j=0;j<i;j++){
          const a=points[i],b=points[j],t=ax[A.axis(a,b)];
          if(t>=0&&stamp[A.minus(t,A.plus(a,b))]!==counter){
            bad=true;
            break;
          }
        }
        if(bad){
          counts[2]++;
          continue;
        }
        if(points.some(p=>physical[p]===2)){
          counts[3]++;
          continue;
        }counts[4]++;
        hit.push([code,u,l,[...points].sort((a,b)=>a-b)]);
      }
    }
  }
  return [counts,hit];
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [from,to,out]=process.argv.slice(2),lo=Number(from),hi=Number(to);
  if(!out||!Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||hi>33880||lo>=hi)throw Error('Expected START STOP OUTPUT, 0 <= START < STOP <= 33880');
  const c=prepare(),ctx=quadraticSetup(c.A,c.base,[11,243,322,416,892,901]);
  if(ctx.pts.includes(3)||c.initial.size!==109)throw Error('Wrong marked input');
  const needs=anchorRequirements(c.base,c.A,c.initial),quotients=enumerateSixQuotients(),tests=[];
  for(let i=lo;i<hi;i++){
    const q=quotients[i],f=quadraticFit(ctx,q);
    if(f.end)continue;
    const t=fullQuadraticOptions(ctx,q,f,quadraticTable(ctx,q,f),c.row,c.initial,3,needs);
    tests.push([i,f.p.length,...t]);
  }
  writeFileSync(out,JSON.stringify(tests)+'\n');
}
