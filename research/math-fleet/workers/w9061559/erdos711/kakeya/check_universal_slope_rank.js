"use strict";
function audit(){
  const out={families:0,rows:0,edges:0,cycles:0,fieldChecks:0,rankChecks:0,pairCertificates:0,positiveParallelPairs:0,nonparallelPairs:0,unitSlopeChecks:0,projectionExperiments:0,projectionPairs:0,fullLines:0,fieldProjectionChecks:0,failures:0};
  const ok=(x,m)=>{if(!x)throw Error(m)};
  let seed=123456789; const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const mod=(a,p)=>((a%p)+p)%p;
  const inv=(a,p)=>{a=mod(a,p);for(let b=1;b<p;b++)if(a*b%p===1)return b;throw Error("zero inverse")};
  const zero=n=>Array(n).fill(0);
  function basis(rows,n,p){
    const b=[];
    for(let a of rows){
      a=a.map(x=>mod(x,p));
      for(const {i,v} of b){let c=a[i];if(c)a=a.map((x,j)=>mod(x-c*v[j],p))}
      const i=a.findIndex(x=>x!==0);if(i<0)continue;
      const c=inv(a[i],p);a=a.map(x=>x*c%p);
      for(const q of b){const x=q.v[i];if(x)q.v=q.v.map((v,j)=>mod(v-x*a[j],p))}
      b.push({i,v:a});b.sort((a,b)=>a.i-b.i);
    }
    return b;
  }
  function reduce(a,b,p){a=a.map(x=>mod(x,p));for(const {i,v} of b){let c=a[i];if(c)a=a.map((x,j)=>mod(x-c*v[j],p))}return a;}
  const e=(n,i)=>{let v=zero(n);v[i]=1;return v};
  const add=(a,b,c=1)=>a.map((x,i)=>x+c*b[i]);
  const key=a=>a.join(",");
  const families=[];
  for(let q=0;q<180;q++){
    const k=2+rand(6), n=3+rand(12), m=1+rand(n), ds=[];
    while(ds.length<m){const d=1+rand(n);if(!ds.includes(d))ds.push(d)}
    const xs=ds.map(d=>q%4===0?0:q%4===1?d*(rand(7)-3):rand(31)-15);
    families.push({k,ds,xs})
  }
  // The contiguous support realizes many steps and forces true normalized parallelism.
  for(let k=2;k<=7;k++)for(let m=2;m<=7;m++)families.push({k,ds:Array.from({length:m},(_,i)=>i+1),xs:Array(m).fill(0)});
  for(const {k,ds,xs} of families){
    const m=ds.length, sites=[...new Set(ds.flatMap((d,i)=>Array.from({length:k},(_,j)=>xs[i]+j*d)))].sort((a,b)=>a-b), s=sites.length;
    const idx=new Map(sites.map((x,i)=>[x,i])), rr=ds.map((d,i)=>Array.from({length:k},(_,j)=>idx.get(xs[i]+j*d)));
    const edges=rr.flatMap((r,i)=>r.slice(1).map((b,j)=>({a:r[j],b,i})));
    const parent=Array.from({length:s},(_,i)=>i);
    const root=x=>{while(parent[x]!==x)x=parent[x];return x};
    const tree=Array.from({length:s},()=>[]),extra=[];
    for(const edge of edges){const {a,b,i}=edge;if(root(a)===root(b))extra.push(edge);else{parent[root(a)]=root(b);tree[a].push([b,i,1]);tree[b].push([a,i,-1])}}
    const comps=new Set(parent.map((_,i)=>root(i))).size;
    // Integrate the symbolic slope assignment along the tree.
    const potentials=Array(s).fill(null);
    for(let a=0;a<s;a++)if(potentials[a]===null){potentials[a]=zero(m);const stack=[a];while(stack.length){const u=stack.pop();for(const [v,i,sign] of tree[u])if(potentials[v]===null){potentials[v]=add(potentials[u],e(m,i),sign);stack.push(v)}}}
    const C=extra.map(({a,b,i})=>add(add(potentials[b],potentials[a],-1),e(m,i),-1));
    ok(C.length===edges.length-s+comps,"cycle count");
    for(const c of C)ok(c.reduce((v,x,i)=>v+x*ds[i],0)===0,"integer slope vector");
    const H=rr.flatMap(r=>r.slice(2).map((c,j)=>add(add(e(s,c),e(s,r[j+1]),-2),e(s,r[j]))));
    const v=rr.map(r=>add(e(s,r[1]),e(s,r[0]),-1));
    out.families++;out.rows+=m;out.edges+=edges.length;out.cycles+=C.length;
    for(const p of [2,3,5,7].filter(p=>p<=k)){
      const cb=basis(C,m,p),hb=basis(H,s,p);
      // The dimension of site assignments is slope nullity plus component constants.
      ok(s-hb.length===m-cb.length+comps,"rank identity");out.rankChecks++;out.fieldChecks++;
      for(let i=0;i<m;i++)for(let j=0;j<k;j++){
        const lhs=add(add(e(s,rr[i][j]),e(s,rr[i][0]),-1),v[i],-j);
        ok(reduce(lhs,hb,p).every(x=>x===0),"affine index");out.unitSlopeChecks++;
      }
      const units=ds.map((d,i)=>mod(d,p)?i:-1).filter(i=>i>=0);
      const vectors=units.map(i=>reduce(v[i],hb,p).map(x=>x*inv(ds[i],p)%p));
      const classes=new Map();
      for(const w of vectors){const z=key(w);classes.set(z,(classes.get(z)||0)+1);ok(mod(w.reduce((t,x,i)=>t+x*sites[i],0),p)===1,"normalization")}
      const t=classes.size,u=units.length;let pairs=0;
      for(let a=0;a<u;a++)for(let b=a+1;b<u;b++){
        const i=units[a],j=units[b];
        const c=add(e(m,i).map(x=>x*ds[j]),e(m,j),-ds[i]);
        const cert=reduce(c,cb,p).every(x=>x===0),same=key(vectors[a])===key(vectors[b]);
        ok(cert===same,"two-coordinate certificate");
        out.pairCertificates++;if(same){pairs++;out.positiveParallelPairs++}else out.nonparallelPairs++;
      }
      ok(pairs===[...classes.values()].reduce((a,b)=>a+b*(b-1)/2,0),"parallel pairs");
      ok(cb.length>=u-t,"rank lower bound");if(t)ok(2*pairs*t>=u*u-u*t,"Cauchy pair lower bound");
      // Project using random linear functionals on quotient representatives; verify full lines.
      for(let rep=0;rep<3;rep++){
        const h=2, L=Array.from({length:h},()=>Array.from({length:s},()=>rand(p)));
        const f=w=>L.map(l=>mod(w.reduce((z,x,i)=>z+x*l[i],0),p));
        const project=i=>[...f(reduce(e(s,i),hb,p)),mod(sites[i],p)];
        const points=new Set(sites.map((_,i)=>key(project(i))));
        ok(points.size<=s,"image size");
        for(const i of units){const a=project(rr[i][0]),b=project(rr[i][1]),d=add(b,a,-1);const line=new Set(Array.from({length:p},(_,j)=>key(add(a,d,j).map(x=>mod(x,p)))));ok(line.size===p&&[...line].every(x=>points.has(x)),"full line");out.fullLines++}
        out.fieldProjectionChecks++;
      }
    }
  }
  // Exhaust every linear functional in small spaces for exact collision probabilities.
  for(const p of [2,3,5])for(let dim=1;dim<=3;dim++){
    const all=Array.from({length:p**dim},(_,x)=>Array.from({length:dim},(_,j)=>Math.floor(x/p**j)%p));
    for(let a=0;a<all.length;a++)for(let b=a+1;b<all.length;b++){
      const diff=add(all[a],all[b],-1);
      const z=all.filter(l=>mod(l.reduce((s,x,i)=>s+x*diff[i],0),p)===0).length;
      ok(z*p===all.length,"projection collision probability");out.projectionPairs++;
    }
    out.projectionExperiments++;
  }
  ok(out.positiveParallelPairs>0&&out.nonparallelPairs>0,"negative and positive controls");
  return out;
}
if (typeof module !== "undefined") module.exports = {audit};
if (typeof require !== "undefined" && require.main === module) console.log(JSON.stringify(audit(),null,2));
