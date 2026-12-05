'use strict';

function rootedCompletions(dirs,fixed){
  const ray=Array.from({length:12},(_,i)=>2*dirs[i>>1]-1+(i&1)),fixedSet=new Set(fixed.map(r=>r.slice().sort((a,b)=>a-b).join(','))),C=[],ci=Array.from({length:144},()=>[]),used=new Uint8Array(144);
  for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)for(let c=b+1;c<12;c++)if((a>>1)!==(b>>1)&&(a>>1)!==(c>>1)&&(b>>1)!==(c>>1)){
    const r=[ray[a],ray[b],ray[c]].sort((a,b)=>a-b),p=[12*a+b,12*a+c,12*b+c],idx=C.length;
    C.push({r,p});
    for(let v of p)ci[v].push(idx);
  }
  const take=[];
  for(let i=0;i<C.length;i++)if(fixedSet.has(C[i].r.join(','))){take.push(i);
    for(let v of C[i].p){if(used[v])throw Error('conflicting fixed pair');
      used[v]=1;
    }}
  const mandatory=take.slice();
  const out=[];
  function go(){if(take.length===20){out.push(take.filter(i=>!mandatory.includes(i)).slice());
      return;
    }
    let best=null;
    for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)if((a>>1)!==(b>>1)&&!used[12*a+b]){
      let q=ci[12*a+b].filter(i=>C[i].p.every(z=>!used[z]));
      if(!q.length)return;
      if(!best||q.length<best.length)best=q;
    }
    for(let i of best){for(let z of C[i].p)used[z]=1;
      take.push(i);
      go();
      take.pop();
      for(let z of C[i].p)used[z]=0;
    }
  }
  go();
  return {candidates:C.map(x=>x.r),mandatory,options:out};
}

function saturateGroups(lines,options={}){
  const pair=new Int16Array(133*133).fill(-1),rowId=new Int16Array(133*133).fill(-1),unique=[],seenLine=new Set();
  for(let r of lines){const k=r.slice().sort((a,b)=>a-b).join(',');
    if(seenLine.has(k))continue;
    seenLine.add(k);
    unique.push(r);
    let idx=unique.length-1;
    for(let j=0;j<3;j++){let a=r[j],b=r[(j+1)%3],c=r[(j+2)%3];
      if(pair[a*133+b]>=0&&pair[a*133+b]!==c)throw Error('pair');
      pair[a*133+b]=pair[b*133+a]=c;
      rowId[a*133+b]=rowId[b*133+a]=idx;
    }}
  const classes=[],parent=[],index=new Map(),visited=new Set();
  let unions=0,derived=0;
  function find(j){while(parent[j]!==j){parent[j]=parent[parent[j]];
      j=parent[j];
    }
    return j;
  }
  function closure(xs,keep=true){const vals=[...new Set(xs)],known=new Set(vals),steps=[];
    for(let b=1;b<vals.length&&vals.length<=13;b++)for(let a=0;a<b&&vals.length<=13;a++){let k=vals[a]*133+vals[b],c=pair[k];
      if(c>=0&&!known.has(c)){vals.push(c);
        known.add(c);
        if(keep)steps.push(rowId[k]);
      }}
    return {p:vals.sort((a,b)=>a-b),steps};
  }
  function keys(u){let ks=[];
    for(let k=2;k<u.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){let a=u[i],b=u[j],c=u[k],abc=133*(133*a+b)+c;
      const ab=pair[a*133+b],ac=pair[a*133+c],bc=pair[b*133+c];
      if((ab>=0&&ab!==c)||(ac>=0&&ac!==b)||(bc>=0&&bc!==a))ks.push(-1-abc);
      for(let l=k+1;l<u.length;l++)ks.push(133*abc+u[l]);
    }
    return ks;
  }
  function place(row,x){
    const c=closure([...row,x]);
    const signature=c.p.join(',');
    if(visited.has(signature))return null;
    visited.add(signature);
    if(c.p.length>13)return {status:'overflow',origin:[row,x],points:c.p};
    let u={p:c.p,sources:[[row,x]],mergeProof:[]},id=classes.length;
    classes.push(u);
    parent.push(id);
    while(true){
      let ks=keys(u.p),other=-1,shared=null;
      for(let k of ks)if(index.has(k)){let j=find(index.get(k));
        if(j!==id){other=j;
          shared=k;
          break;
        }}
      if(other===-1){for(let k of ks)index.set(k,id);
        return null;
      }
      let v=classes[other];
      if(u.p.every(t=>v.p.includes(t))){parent[id]=other;
        return null;
      }
      if(v.p.every(t=>u.p.includes(t))){parent[other]=id;
        continue;
      }
      const full=closure([...u.p,...v.p]),src=u.sources.concat(v.sources);
      unions++;
      if(full.steps.length)derived++;
      if(full.p.length>13)return {status:'incompatible',left:u.p,right:v.p,points:full.p,shared:u.p.filter(x=>v.p.includes(x)),sources:src,merges:unions};
      parent[other]=id;
      u={p:full.p,sources:src};
      classes[id]=u;
    }
  }
  for(let r of unique)for(let x=0;x<133;x++)if(!r.includes(x)){const bad=place(r,x);
    if(bad)return bad;
  }
  const live=classes.flatMap((v,i)=>find(i)===i?[v]:[]),hist=Array(14).fill(0);
  for(let v of live)hist[v.p.length]++;
  return {status:'consistent',total:live.length,bySize:hist,unions,derived,groups:options.groups?live:null};
}

function lineIntersections(A,groups){
  const third=new Int16Array(133*133).fill(-1);
  for(let r of A)for(let i=0;i<3;i++){let a=r[i],b=r[(i+1)%3],c=r[(i+2)%3];
    third[133*a+b]=third[133*b+a]=c;
  }
  const by=new Map();
  for(let g=0;g<groups.length;g++){const v=groups[g].p;
    for(let j=2;j<v.length;j++)for(let i=1;i<j;i++)for(let k=0;k<i;k++){
      const a=v[k],b=v[i],c=v[j];
      if(third[133*a+b]>=0||third[133*a+c]>=0||third[133*b+c]>=0)continue;
      const code=133*(133*a+b)+c;
      if(!by.has(code))by.set(code,[g]);
      else by.get(code).push(g);
    }}
  const forcing=[],ambiguous=[];
  function join(p,q){let u=Array.from(new Set([...p,...q]));
    for(let j=1;j<u.length&&u.length<14;j++)for(let i=0;i<j&&u.length<14;i++){const x=third[133*u[i]+u[j]];
      if(x>=0&&!u.includes(x))u.push(x);
    }
    return u.sort((a,b)=>a-b);
  }
  for(let [key,list] of by)if(list.length>=2){
    const r=[(key/(133*133))|0,(key/133|0)%133,key%133];
    let proof=null;
    for(let j=1;j<list.length&&!proof;j++)for(let i=0;i<j&&!proof;i++){let p=groups[list[i]],q=groups[list[j]],h=join(p.p,q.p);
      if(h.length>13)proof={r,origins:[p.sources,q.sources],sets:[p.p,q.p],joint:h};
    }
    if(proof)forcing.push(proof);
    else ambiguous.push({r,planes:list.length});
  }
  return {forcing,ambiguous};
}

function intersectionConsequences(all,max=40, rounds=3){
  const sat=saturateGroups,inter=lineIntersections,own=all.map((_,i)=>[i]),L=all.slice(),key=r=>r.slice().sort((a,b)=>a-b).join(','),explain=(ids)=>Array.from(new Set(ids.flatMap(i=>own[i]))).sort((a,b)=>a-b);
  let trace=[];
  function depsFor(w){const p=new Set(w.joint);
    return explain(L.flatMap((r,i)=>r.every(x=>p.has(x))?[i]:[]));
  }
  function getClash(x,kind){const p=new Set(x.points);
    return {plane:kind,goals:x,indices:explain(L.flatMap((r,i)=>r.every(y=>p.has(y))?[i]:[])),seed:x.sources?.[0]?.[0].slice(0,2).concat(x.sources[0][1])??x.origin?.[0].slice(0,2).concat(x.origin[1])??[]};
  }
  for(let it=0;it<rounds;it++){
    const result=sat(L,{groups:true});
    if(result.status!=='consistent')return {bad:[getClash(result,-8)],trace};
    const f=inter(L,result.groups).forcing;
    trace.push(f.length);
    if(!f.length)return {bad:[],trace,lines:L};
    const taken=new Map();
    for(let i=0;i<L.length;i++)for(let j=0;j<3;j++)taken.set(key([L[i][j],L[i][(j+1)%3]]),{r:L[i],ids:own[i]});
    const bad=[];
    for(let v of f){const deps=depsFor(v);
      for(let j=0;j<3;j++){let pair=key([v.r[j],v.r[(j+1)%3]]),prev=taken.get(pair);
        if(prev&&key(prev.r)!==key(v.r))bad.push({plane:-7,seed:v.r,goals:[v,prev.proof??prev.r],indices:Array.from(new Set([...deps,...prev.ids])).sort((a,b)=>a-b)});
        else taken.set(pair,{r:v.r,ids:deps,proof:v});
      }
      L.push(v.r);
      own.push(deps);
    }
    if(bad.length)return {bad:bad.slice(0,max),trace};
  }
  return {bad:[],trace,lines:L,limit:true};
}

function table(rows){const t=new Int16Array(133*133).fill(-1);
  for(const row of rows){if(row.length!==3||new Set(row).size!==3||row.some(x=>!Number.isInteger(x)||x<0||x>=133))throw Error('improper line');
    for(let i=0;i<3;i++){const a=row[i],b=row[(i+1)%3],c=row[(i+2)%3],n=133*a+b;
      if(t[n]>=0&&t[n]!==c)throw Error('pair is assigned twice');
      t[n]=t[133*b+a]=c;
    }}
  return t;
}

function closure(t,seed, bound=14){const u=[...new Set(seed)];
  for(let j=1;j<u.length&&u.length<bound;j++)for(let i=0;i<j&&u.length<bound;i++){const x=t[133*u[i]+u[j]];
    if(x>=0&&!u.includes(x))u.push(x);
  }
  return u;
}

function isHull(t,U){for(let k=2;k<U.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){const H=closure(t,[U[i],U[j],U[k]]);
    if(U.every(x=>H.includes(x)))return true;
  }
  return false;
}

function incompatible(t,U,V){const a=U.filter(x=>V.includes(x));
  if(a.length<3)return false;
  let same=a.length>=4;
  if(!same)for(let i=0;i<3;i++){let x=t[133*a[i]+a[(i+1)%3]];
    if(x>=0&&x!==a[(i+2)%3])same=true;
  }
  return same&&closure(t,U.concat(V)).length>13;
}

function extendsPlane(U,rows){const v=U.slice();
  while(v.length<13)v.push(-1-v.length);
  const s=new Set(v),covered=new Uint8Array(169),cn=[],by=Array.from({length:169},()=>[]);
  for(let row of rows)if(row.every(x=>s.has(x)))for(let i=0;i<3;i++){const a=v.indexOf(row[i]),b=v.indexOf(row[(i+1)%3]);
    covered[13*Math.min(a,b)+Math.max(a,b)]=1;
  }
  for(let k=2;k<13;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){const ps=[13*i+j,13*i+k,13*j+k];
    if(ps.some(p=>covered[p]))continue;
    let a=cn.length;
    cn.push(ps);
    for(let p of ps)by[p].push(a);
  }
  function search(){let best=null;
    for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)if(!covered[13*i+j]){let opts=by[13*i+j].filter(n=>cn[n].every(p=>!covered[p]));
      if(!opts.length)return false;
      if(!best||opts.length<best.length)best=opts;
    }
    if(!best)return true;
    for(const n of best){for(let p of cn[n])covered[p]=1;
      if(search())return true;
      for(let p of cn[n])covered[p]=0;
    }
    return false;
  }
  return search();
}

function validate(c,D,bare,P){const rows=[...bare,...c.forbid.map(([j,r])=>{if(!D[j].options.some(a=>a.includes(r)))throw Error('empty literal');
    return D[j].candidates[r];
  })],t=table(rows),H=closure(t,c.seed);
  if(H.length>13)return true;
  if(c.targetPlane>=0)return incompatible(t,H,P[c.targetPlane]);
  switch(c.targetPlane){case -1:return false;
    case -2:case -4:return !extendsPlane(H,rows);
    case -3:{const U=c.goals[0];
      return isHull(t,U)&&incompatible(t,H,U);
    }case -5:{const [U,V]=c.goals;
      return isHull(t,U)&&isHull(t,V)&&incompatible(t,U,V);
    }case -7:case -8:return intersectionConsequences(rows,1,4).bad.length>0;
    default:throw Error('classifier');
  }}

function incompatibleDomains(D,clauses){
  const all=D.map(d=>(1n<<BigInt(d.options.length))-1n),rows=D.map(d=>d.candidates.map((_,r)=>d.options.reduce((s,o,i)=>o.includes(r)?s|(1n<<BigInt(i)):s,0n)));
  const C=clauses.map(c=>{const m=new Map();
    for(const[j,r]of c.forbid)m.set(j,(m.get(j)??all[j])&rows[j][r]);
    return [...m];
  });
  function bits(n){let c=0;
    while(n){n&=n-1n;
      c++;
    }
    return c;
  }
  let states=0;
  function search(v,remaining){
    states++;
    let changed=true;
    while(changed){changed=false;
      const live=[];
      for(const idx of remaining){const rule=C[idx];
        let uncertain=0,pivot=null,impossible=false;
        for(const [j,m]of rule){const present=v[j]&m;
          if(!present){impossible=true;
            break;
          }
          if(present!==v[j]){uncertain++;
            pivot=[j,m];
          }}
        if(impossible)continue;
        if(!uncertain)return false;
        if(uncertain===1){const[j,m]=pivot;
          v[j]&=~m;
          if(!v[j])return false;
          changed=true;
        }else live.push(idx);
      }remaining=live;
    }
    if(!remaining.length)return true;
    let pivot=-1,width=Infinity,frequency=-1;
    const freq=Array(D.length).fill(0);
    for(const idx of remaining)for(const[j,m]of C[idx])if(v[j]&~m)freq[j]++;
    for(let j=0;j<v.length;j++){const w=bits(v[j]);
      if(w>1&&freq[j]&&(w<width||w===width&&freq[j]>frequency)){pivot=j;
        width=w;
        frequency=freq[j];
      }}
    if(pivot<0)throw Error('unresolved forbidden combination');
    for(let opts=v[pivot];opts;opts&=opts-1n){const next=v.slice();
      next[pivot]=opts&-opts;
      if(search(next,remaining))return true;
    }
    return false;
  }
  return {satisfiable:search(all.slice(),C.map((_,i)=>i)),states};
}

function check(input,C,doSearch=true){
  const {externalPlanes:planes,forcedPlaneSeeds:seeds,rootDirectionSets:dirs}=input;
  const key=x=>x.slice().sort((a,b)=>a-b).join(',');
  function demand(ok,why){if(!ok)throw Error(why);
  }
  demand(planes.length===8,'eight given sections');
  for(const L of planes){const U=new Set(L.flat());
    demand(U.size===13&&!U.has(0)&&L.length===26&&new Set(L.map(key)).size===26,'section size');
    table(L);
  }
  const bare=Array.from({length:66},(_,i)=>[0,2*i+1,2*i+2]).concat(planes.flat()),t=table(bare),P=seeds.map(s=>closure(t,s));
  demand(P.length===17&&P.every(U=>U.length===13)&&new Set(P.map(key)).size===17,'forced thirteen-sets');
  const D=dirs.map(v=>{const U=new Set([0,...v.flatMap(x=>[2*x-1,2*x])]);
    demand(v.length===6&&P.some(w=>w.every(x=>U.has(x))),'root plane must be forced');
    const fixed=bare.filter(r=>!r.includes(0)&&r.every(x=>U.has(x)));
    return rootedCompletions(v,fixed);
  });
  demand(new Set(dirs.map(key)).size===9,'nine different rooted planes');
  const classifier={};
  for(let i=0;i<C.length;i++){const c=C[i];
    demand(validate(c,D,bare,P),'invalid geometric clause '+i);
    const k=c.targetPlane>=0?'known plane':String(c.targetPlane);
    classifier[k]=(classifier[k]??0)+1;
  }
  const res={external_planes:8,distinct_initial_lines:new Set(bare.map(key)).size,forced_13_point_hulls:P.length,root_fillings:D.map(d=>d.options.length),joint_possibilities:String(D.reduce((a,d)=>a*BigInt(d.options.length),1n)),verified_geometric_clauses:C.length,clauses_by_rule:classifier};
  if(doSearch){const q=incompatibleDomains(D,C);
    demand(q.satisfiable===false,'a feasible simultaneous assignment survives');
    res.exhaustive_search=q;
  }
  return {receipt:res,options:D.map(d=>d.options)};
}

const fs = require('node:fs');
const path = require('node:path');
const read = name => JSON.parse(fs.readFileSync(path.join(__dirname, name), 'utf8'));
const clauses = read('clauses-1.json').concat(read('clauses-2.json'));
const run = check(read('eight-sections.json'), clauses);
console.log(JSON.stringify(run.receipt, null, 2));
if (process.argv[2]) {
  fs.writeFileSync(path.join(process.argv[2], 'domains.json'), JSON.stringify(run.options));
  fs.writeFileSync(path.join(process.argv[2], 'forbidden.json'), JSON.stringify(clauses.map(c => c.forbid)));
}
