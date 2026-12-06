import {writeFileSync} from 'node:fs';
import {loadInputs,replay,verifyNegativeGluing} from './verify.mjs';

// Shapes are known signed closures of noncollinear seed triples, represented up to translation.
function growCatalogue(A,original,extra){
  const N=2187,D=new Int16Array(N).fill(-1);
  for(const [d,t] of [...original,...extra])for(const z of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])D[z]=t;
  const raw=[];
  for(let d=1;d<N;d++)if(D[d]>=0)raw.push(d,A.neg[d]);
  const roots=new Set(),shapes=new Map(),baseD=new Map(original);
  const canonTri=(a,b)=>{
    const r=[a,b],s=[A.neg[a],A.minus(b,a)],t=[A.neg[b],A.minus(a,b)];
    return Math.min(...[r,s,t].map(([x,y])=>Math.min(x,y)*N+Math.max(x,y)));
  };
  for(let j=1;j<raw.length;j++)for(let i=0;i<j;i++)roots.add(canonTri(raw[i],raw[j]));
  function normal(S){
    let best=null,origin;
    for(const x of S){
      const m=S.map(y=>A.minus(y,x)).sort((a,b)=>a-b);
      if(!best||m.some((v,i)=>v!==best[i]&&m.slice(0,i).every((t,j)=>t===best[j])&&v<best[i])){
        best=m;
        origin=x;
      }
    }
    return {set:best,origin};
  }
  const seen=new Uint32Array(N);
  let stamp=0;
  for(const h of roots){
    const seed=[0,h/N|0,h%N],p=seed.slice();
    stamp++;
    for(const a of seed)seen[a]=stamp;
    for(let i=1;i<p.length&&p.length<28;i++)for(let j=0;j<i&&p.length<28;j++){
      const a=p[i],b=p[j],d=A.axis(a,b),t=D[d];
      if(t<0)continue;
      const z=A.minus(t,A.plus(a,b));
      if(seen[z]!==stamp){
        p.push(z);
        seen[z]=stamp;
      }
    }
    if(p.length<=3)continue;
    const r=normal(p),key=r.set.join();
    if(!shapes.has(key))shapes.set(key,{seed:seed.map(x=>A.minus(x,r.origin)),points:r.set});
  }
  return {D,raw:raw.length,seeds:roots.size,shapes:[...shapes.values()]};
}

function ambiguousTriples(A,native,extra,shapes){
  const N=2187,D=new Int16Array(N).fill(-1);
  for(const [d,t]of [...native,...extra])for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])D[e]=t;
  const groups=new Map();
  for(let k=0;k<shapes.length;k++){
    const p=shapes[k].points;
    for(let i=2;i<p.length;i++)for(let j=1;j<i;j++)for(let h=0;h<j;h++){
      const tri=[p[i],p[j],p[h]];
      if(tri.some((x,a)=>D[A.axis(x,tri[(a+1)%3])]>=0))continue;
      let best=Infinity,orig=[];
      for(const a of tri){
        const other=tri.filter(x=>x!==a).map(x=>A.minus(x,a)).sort((u,v)=>u-v),key=other[0]*N+other[1];
        if(key<best){
          orig=[a];
          best=key;
        }else if(key===best)orig.push(a);
      }
      if(!groups.has(best))groups.set(best,[]);
      for(const a of orig)groups.get(best).push([k,A.neg[a]]);
    }
  }
  return [...groups].filter(([,g])=>g.length>=2);
}

// Hypothetically putting both source fragments in one plane lets us take pair joins,
// glue on four common points, or use a certified noncollinear triple (the collinear total is forbidden).
function makeNegativeGroupHull(A,native,extra,shapes,negative){
  const N=2187,D=new Int16Array(N).fill(-1);
  for(const [d,t]of [...native,...extra])for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])D[e]=t;
  const fs=shapes.map(x=>x.points),index=new Map(),sk=(a,b,c)=>{
    const u=A.minus(b,a),v=A.minus(c,a);
    return Math.min(u,v)*N+Math.max(u,v);
  };
  for(let k=0;k<fs.length;k++){
    const p=fs[k];
    for(let i=2;i<p.length;i++)for(let j=1;j<i;j++)for(let h=0;h<j;h++){
      const tri=[p[i],p[j],p[h]];
      for(let s=0;s<3;s++){
        const a=tri[s],key=sk(a,tri[(s+1)%3],tri[(s+2)%3]);
        if(!index.has(key))index.set(key,[]);
        index.get(key).push(k*N+a);
      }
    }
  }
  return (start,quick=false)=>{
    const P=[...new Set(start)],S=new Set(P),seen=new Set(),steps=[];
    let pair=1,tri=2;
    while((pair<P.length||tri<P.length)&&P.length<28){
      for(;pair<P.length&&P.length<28;pair++)for(let j=0;j<pair&&P.length<28;j++){
        const x=P[pair],y=P[j],d=A.axis(x,y),t=D[d];
        if(t<0)continue;
        const z=A.minus(t,A.plus(x,y));
        if(!S.has(z)){
          S.add(z);
          P.push(z);
          steps.push({join:[x,y,d,t,z]});
        }
      }
      if(P.length>=28||tri>=P.length)continue;
      const i=tri++,a=P[i];
      for(let j=1;j<i&&P.length<28;j++)for(let h=0;h<j&&P.length<28;h++){
        const list=index.get(sk(a,P[j],P[h]));
        if(!list)continue;
        for(const ent of list){
          const k=ent/N|0,s=A.minus(a,ent%N),tag=k*N+s;
          if(seen.has(tag))continue;
          const pp=fs[k].map(x=>A.plus(x,s)),ss=pp.filter(x=>S.has(x));
          if(ss.length===pp.length){
            seen.add(tag);
            continue;
          }
          let why=null,missing=null;
          if(ss.length>=4)why=ss.slice(0,4);
          else for(let v=0;v<3;v++){
            const x=ss[v],y=ss[(v+1)%3],z=ss[(v+2)%3],d=A.axis(x,y),t=D[d];
            if(t>=0&&A.minus(t,A.plus(x,y))!==z){
              why=[x,y,z,d,t];
              break;
            }
          }
          if(!why&&ss.length===3){
            const [x,y,z]=ss,required=A.plus(x,A.plus(y,z));
            for(const axis of [A.axis(x,y),A.axis(y,z),A.axis(z,x)]){
              const bit=axis*N+required;
              if(negative[bit>>3]>> (bit&7) &1){
                why=[x,y,z];
                missing=[axis,required];
                break;
              }
            }
          }
          if(!why)continue;
          seen.add(tag);
          steps.push(missing?{fragment:k,shift:s,shared:why,forbidden:missing}:{fragment:k,shift:s,shared:why});
          for(const x of pp)if(!S.has(x)){
            S.add(x);
            P.push(x);
            if(P.length>=28)break;
          }
          if(P.length>=28)break;
        }
      }
    }
    return {points:P,steps};
  };
}

function fastAxisInference(c,d,t,F){
  const {A,native}=c,assumption=[[d,t]],cat=F.cat(A,native,assumption),sh=cat.shapes;
  const seed=sh.find(q=>q.points.length>=28);
  if(seed)return {d,t,end:'primitive-overflow',seed:seed.seed};
  const groups=F.amb(A,native,assumption,sh),h=F.hull(A,native,assumption,sh),forced=[],used=new Set(),D=new Map(native);
  let checked=0,distinctPlacements=0;
  for(const u of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])D.set(u,t);
  for(const [key,list]of groups){
    const placements=new Map();
    for(const r of list){
      const p=sh[r[0]].points.map(x=>A.plus(x,r[1])).sort((x,y)=>x-y),s=p.join(',');
      if(!placements.has(s))placements.set(s,{r,p});
    }
    const entries=[...placements.values()],a=key/2187|0,b=key%2187;
    distinctPlacements+=entries.length;
    let done=false;
    for(let i=1;i<entries.length&&!done;i++)for(let j=0;j<i;j++){
      const {p:X,r:s}=entries[i],{p:Y,r:u}=entries[j];
      if(X.every(x=>Y.includes(x))||Y.every(y=>X.includes(y)))continue;
      checked++;
      const q=h([...new Set([...X,...Y])]);
      if(q.points.length<28)continue;
      for(const [k]of [s,u])used.add(k);
      for(const r of q.steps)if(r.fragment!==undefined)used.add(r.fragment);
      forced.push({triple:[0,a,b],total:A.plus(a,b),source:[s,u],proof:q});
      done=true;
      break;
    }
  }
  let clash=null;
  for(const v of forced){
    const [o,a,b]=v.triple;
    for(const e of [A.rep[a],A.rep[b],A.axis(a,b)]){
      if(D.has(e)&&D.get(e)!==v.total){
        clash=[e,D.get(e),v.total];
        break;
      }D.set(e,v.total);
    }
    if(clash)break;
  }
  let last=null;
  if(forced.length&&!clash){
    const extra=forced.map(r=>[A.rep[r.triple[1]],r.total]);
    last=F.cat(A,native,[...assumption,...extra]).shapes.find(q=>q.points.length>=28)?.seed??null;
  }
  return {d,t,primitive_shapes:sh.length,ambiguous_triangle_classes:groups.length,distinct_placements:distinctPlacements,noncontained_pairs_tested:checked,forced,clash,secondary_overflow_seed:last,shapes:Object.fromEntries([...used].map(k=>[k,sh[k]]))};
}

const c=loadInputs(),lo=Number(process.argv[2]),hi=Number(process.argv[3]),out=process.argv[4];
if(!out||!Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||hi>c.input.codes.length||lo>=hi)throw Error('Expected LO HI OUTPUT');
const f={cat:growCatalogue,amb:ambiguousTriples,hull:(a,n,e,s)=>makeNegativeGroupHull(a,n,e,s,c.negative)},cases=[];
for(let i=lo;i<hi;i++) {
  const code=c.input.codes[i],g=fastAxisInference(c,Math.floor(code/2187),code%2187,f);
  cases.push({index:i,code,geometry:g,audit:verifyNegativeGluing(c,g,c.negative)});
}
const packet={lo,hi,domain_sha256:c.input.domain_sha256,mask_sha256:c.input.mask_sha256,cases};
const results=replay(packet,c);
writeFileSync(out,JSON.stringify(packet)+'\n');
console.log(JSON.stringify({lo,hi,direct_exclusions:results.filter(x=>x.terminal).length,signed_implications:results.reduce((sum,x)=>sum+x.implied.length,0)}));
