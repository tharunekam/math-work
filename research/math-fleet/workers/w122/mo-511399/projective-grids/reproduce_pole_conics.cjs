function gcd(a,b) {
  if(a<0n)a=-a;
  if(b<0n)b=-b;
  while(b)[a,b]=[b,a%b];
  return a
}
function lcm(a,b) {
  const z=a/gcd(a,b)*b;
  return z<0n?-z:z
}
function root(n) {
  if(n<0n)throw Error('negative root');
  if(n<2n)return n;
  let x=1n<<BigInt((n.toString(2).length+1)>>1);
  for(;;) {
    let v=(x+n/x)>>1n;
    if(v>=x)return x;
    x=v
  }
}
function Q(n,d=1n) {
  if(n instanceof Fr)return n;
  return new Fr(BigInt(n),BigInt(d))
}
class Fr {
  constructor(n,d) {
    if(d===0n)throw Error('zero divisor');
    let g=gcd(n,d);
    if(d<0n)g=-g;
    this.n=n/g;
    this.d=d/g
  }
  add(v) {
    v=Q(v);
    return Q(this.n*v.d+v.n*this.d,this.d*v.d)
  }
  sub(v) {
    v=Q(v);
    return Q(this.n*v.d-v.n*this.d,this.d*v.d)
  }
  mul(v) {
    v=Q(v);
    return Q(this.n*v.n,this.d*v.d)
  }
  div(v) {
    v=Q(v);
    return Q(this.n*v.d,this.d*v.n)
  }
  sq() {
    return Q(this.n*this.n,this.d*this.d)
  }
  s() {
    return this.n+'/'+this.d
  }
  cmp(v) {
    v=Q(v);
    const c=this.n*v.d-v.n*this.d;
    return c<0n?-1:c>0n?1:0
  }
}
function Eadd(P,Q0,A,B) {
  if(!P)return Q0;
  if(!Q0)return P;
  let [x,y]=P,[X,Y]=Q0,s;
  if(!x.cmp(X)) {
    if(!y.add(Y).n)return null;
    s=x.sq().mul(3).add(A.mul(x).mul(2)).add(B).div(y.mul(2))
  }
  else s=Y.sub(y).div(X.sub(x));
  const z=s.sq().sub(A).sub(x).sub(X);
  return [z,s.mul(x.sub(z)).sub(y)]
}
function catalog(model,radius) {
  const [a,b,c]=model.slice(0,3).map(BigInt),scale=a*b*c,rs=[-a*b,-a*c,-b*c];
  const A=Q(-rs.reduce((s,v)=>s+v,0n)),B=Q(rs[0]*rs[1]+rs[0]*rs[2]+rs[1]*rs[2]);
  let seeds=[];
  for(const t of [0n,...model.slice(3).map(BigInt)]) {
    const v=(1n+a*t)*(1n+b*t)*(1n+c*t),w=root(v);
    if(w*w!==v)throw Error('source point');
    seeds.push([Q(scale*t),Q(scale*w)],[Q(scale*t),Q(-scale*w)])
  }
  let seen=new Map([['infinity',null]]),layer=[null];
  for(let i=0;i<radius;i++) {
    const list=[];
    for(let p of layer)for(let q of seeds) {
      const v=Eadd(p,q,A,B);
      if(!v)continue;
      let k=v[0].s()+','+v[1].s();
      if(!seen.has(k)) {
        seen.set(k,v);
        list.push(v)
      }
    }
    layer=list
  }
  let coord=new Map();
  for(let p of seen.values()) {
    if(!p)continue;
    for(let t of [null,...rs.map(r=>[Q(r),Q(0)])]) {
      let z=Eadd(p,t,A,B);
      if(z&&z[1].n) {
        let x=z[0].div(scale);
        coord.set(x.s(),x)
      }
    }
  }
  const height=v=>v.n<0n?(-v.n>v.d?-v.n:v.d):(v.n>v.d?v.n:v.d);
  return Array.from(coord.values()).sort((a,b)=>height(a)<height(b)?-1:height(a)>height(b)?1:a.cmp(b))
}
function rationalSquare(q) {
  if(q.n<0n)return false;
  let a=root(q.n);
  if(a*a!==q.n)return false;
  let b=root(q.d);
  return b*b===q.d
}
function slopes(height) {
  let out=[];
  for(let q=1;q<=height;q++)for(let p=-height;p<=height;p++)if(gcd(BigInt(p),BigInt(q))===1n)out.push(Q(p,q));
  return out
}
function poleFrom(z0,z1,z2,removed,k) {
  const w0=removed?Q(1).div(z0.sub(removed)):Q(0);
  const B=z=>removed?z0.sub(removed).mul(z.sub(z0)).div(z.sub(removed)):z.sub(z0);
  const b1=B(z1),b2=B(z2),den=b1.mul(k.sq()).sub(b2);
  if(!den.n)return null;
  let s=b2.sub(b1.mul(k)).mul(2).div(den),t=s.sq().add(s.mul(2)).div(b1),w=w0.add(t);
  if(!w.n||!t.n)return null;
  return [z0.sub(Q(1).div(w)),t]
}
function groupsFor(model, {
  anchorCount,comparisonCount,slopeHeight,radius
}) {
  let coords=catalog(model,radius),roots=[null,...model.slice(0,3).map(a=>Q(-1,a))],ks=slopes(slopeHeight);
  let records=[],trials=0,pairs=0,sets=0,max=0;
  for(let ri=0;ri<roots.length;ri++) {
    let r=roots[ri],seen=new Set();
    for(let i=0;i<Math.min(anchorCount,coords.length);i++) {
      let a=coords[i];
      const Bs=coords.slice(0,comparisonCount).map(z=>r?a.sub(r).mul(z.sub(a)).div(z.sub(r)):z.sub(a));
      for(let j=i+1;j<anchorCount;j++)for(let k=j+1;k<anchorCount;k++) {
        for(let s of ks) {
          let pair=poleFrom(a,coords[j],coords[k],r,s);
          if(!pair)continue;
          let [pole,t]=pair;
          let key=pole.s()+'@'+i;
          if(!pole.cmp(coords[j])||!pole.cmp(coords[k])||roots.some(y=>y&&!y.cmp(pole))||seen.has(key))continue;
          seen.add(key);
          trials++;
          let hits=[i,j,k];
          for(let n=0;n<Bs.length;n++)if(n!==i&&n!==j&&n!==k&&coords[n].cmp(pole)&&rationalSquare(Bs[n].mul(t).add(1)))hits.push(n);
          max=Math.max(max,hits.length);
          if(hits.length>=3) {
            sets++;
            records.push([ri,pole.s(),hits.sort((a,b)=>a-b).map(n=>coords[n].s())])
          }
        }
      }
    }
  }
  return  {
    abc:model.slice(0,3),group:coords.length,trials,sets,max,records
  }
}
function parse(s) {
  const [n,d]=s.split('/');
  return Q(n,d)
}
function gcdq(a,b) {
  return Q(gcd(a.n,b.n),lcm(a.d,b.d))
}
function lcmq(a,b) {
  return Q(lcm(a.n,b.n),gcd(a.d,b.d))
}
function normalizeGroups(data,maxLimit=500000) {
  const roots=[null,...data.abc.map(a=>Q(-1,a))],res=new Map(),sizes= {
  },active=new Map(),stats= {
    classes:0,charts:0,eligiblePairs:0,maxIntegerBound:0,held:0,origins:0,hitCharts:0
  };
  for(const [ri,p,items] of data.records) {
    let key=ri+','+p+','+items.slice().sort().join(':');
    if(active.has(key))continue;
    active.set(key,1);
    stats.classes++;
    sizes[items.length]=(sizes[items.length]||0)+1;
    const pole=parse(p);
    const E=roots.filter((e,i)=>i!==ri).map(e=>e?Q(1).div(e.sub(pole)):Q(0)),xs=items.map(parse).filter(z=>z.cmp(pole)).map(z=>Q(1).div(z.sub(pole)));
    for(let sign of [-1,1]) {
      let es=E.map(e=>e.mul(sign)).sort((a,b)=>a.cmp(b)),zs=xs.map(x=>x.mul(sign)).filter(x=>x.cmp(es[2])>0).sort((a,b)=>a.cmp(b));
      if(zs.length<2)continue;
      stats.charts++;
      let us=new Map();
      for(let i=0;i<zs.length;i++)for(let j=0;j<i;j++) {
        let z=zs[j],w=zs[i],least;
        for(let e of es.slice(0,2)) {
          let g=gcdq(z.sub(e),w.sub(e)),M=g.div(es[2].sub(e)),n=(M.n-1n)/M.d;
          if(!least||n<least[0])least=[n,e,g]
        }
        const [nmax,e,g]=least;
        if(nmax<=0n)continue;
        stats.eligiblePairs++;
        stats.maxIntegerBound=Math.max(stats.maxIntegerBound,Number(nmax));
        if(nmax>BigInt(maxLimit)) {
          stats.held++;
          continue
        }
        for(let n=1n;n<=nmax;n++) {
          let u=e.add(g.div(n));
          if(u.cmp(z)>=0||us.has(u.s()))continue;
          if(es.every(t=>[z,w].every(v=>v.sub(t).div(u.sub(t)).d==1n)))us.set(u.s(),u)
        }
      }
      for(let u of us.values()) {
        stats.origins++;
        let h=es.map(e=>u.sub(e)).reduce(lcmq),ts=es.map(e=>h.div(u.sub(e)).n).sort((a,b)=>a<b?-1:a>b?1:0),qq=[];
        for(let z of zs) {
          let n=z.sub(u).div(h);
          if(n.d!==1n||n.n<=0n)continue;
          let y=ts.reduce((b,a)=>b*(1n+a*n.n),1n);
          let sqrt=root(y);
          if(sqrt*sqrt===y)qq.push(String(n.n))
        }
        if(qq.length<2)continue;
        stats.hitCharts++;
        let kk=ts.join(',');
        let rec=res.get(kk)||new Set();
        for(let n of qq)rec.add(n);
        res.set(kk,rec)
      }
    }
  }
  return  {
    abc:data.abc,group:data.group,trials:data.trials,largestClass:data.max,classSizes:sizes,stats,models:Array.from(res,([t,ns])=>[t.split(','),Array.from(ns).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)])
  }
}
function sqrtQ(z) {
  if(!rationalSquare(z))throw Error('not rational square');
  return Q(root(z.n),root(z.d))
}
function twistExpand(model,ri,pole,items,limit=220) {
  const oldRoots=[null,...model.slice(0,3).map(a=>Q(-1,a))],r=oldRoots[ri];
  let es=oldRoots.filter((e,i)=>i!==ri).map(e=>e?Q(1).div(e.sub(pole)):Q(0)).sort((a,b)=>a.cmp(b));
  let d=es[2].sub(es[0]),off=es[0];
  es=es.map(e=>e.sub(off).div(d));
  let tt=items.map(parse).filter(z=>z.cmp(pole)).map(z=>Q(1).div(z.sub(pole)).sub(off).div(d));
  const f=x=>es.reduce((v,e)=>v.mul(x.sub(e)),Q(1));
  const f0=f(tt[0]),A=Q(0).sub(es[0].add(es[1]).add(es[2])),B=es[0].mul(es[1]).add(es[1].mul(es[2])).add(es[2].mul(es[0]));
  let pp=tt.map(x=>[x,sqrtQ(f(x).div(f0))]);
  const pool=new Map();
  function add(x) {
    if(!x||es.some(e=>!e.cmp(x)))return;
    pool.set(x.s(),x);
    for(let i=0;i<3;i++) {
      let e=es[i],v=e.add(e.sub(es[(i+1)%3]).mul(e.sub(es[(i+2)%3])).div(x.sub(e)));
      pool.set(v.s(),v)
    }
  }
  for(let [x,y] of pp)add(x);
  for(let i=0;i<pp.length;i++) {
    let [x,y]=pp[i];
    for(let j=0;j<=i;j++) {
      let [v,w]=pp[j];
      if(!x.cmp(v)) {
        let s=x.sq().mul(3).add(A.mul(x).mul(2)).add(B).div(f0.mul(y).mul(2));
        add(f0.mul(s.sq()).sub(A).sub(x.mul(2)));
        continue
      }
      for(let sign of [1,-1]) {
        let s=w.mul(sign).sub(y).div(v.sub(x));
        add(f0.mul(s.sq()).sub(A).sub(x).sub(v))
      }
    }
  }
  let shape=es[1],q=shape.d,p=shape.n;
  let ordered=Array.from(pool.values()).sort((a,b)=>a.n.toString().length+a.d.toString().length-b.n.toString().length-b.d.toString().length).slice(0,limit).map(z=>z.mul(q));
  return  {
    all:pool.size,used:ordered.length,shape:[p,q],coords:ordered,twist:f0
  }
}
function originsFixed(xs,p,q,limit=200000) {
  xs=xs.filter(z=>z.cmp(q)>0).sort((a,b)=>a.cmp(b));
  let candidates=new Map(),pairs=0,eligible=0,held=0,peak=0,models= {
  };
  for(let i=0;i<xs.length;i++)for(let j=0;j<i;j++) {
    pairs++;
    let z=xs[j],w=xs[i],dg=lcm(z.d,w.d),g0=gcd(z.n,w.n);
    if(g0<=q*dg)continue;
    let gp=gcd(z.n-p*z.d,w.n-p*w.d);
    if(gp<=(q-p)*dg)continue;
    let m0=(g0-1n)/(dg*q),m1=(gp-1n)/(dg*(q-p)),M=m0<m1?m0:m1,e=m0<m1?0n:p,gg=m0<m1?g0:gp;
    eligible++;
    peak=Math.max(peak,Number(M));
    if(M>BigInt(limit)) {
      held++;
      continue
    }
    for(let k=1n;k<=M;k++) {
      let u=Q(gg+e*dg*k,dg*k);
      if(u.cmp(z)>=0||candidates.has(u.s()))continue;
      let ok=true;
      for(let t of [0n,p,q]) {
        let gu=u.n-t*u.d;
        for(let v of [z,w])if(((v.n-t*v.d)*u.d)%(v.d*gu))ok=false
      }
      if(ok)candidates.set(u.s(),u)
    }
  }
  for(let u of candidates.values()) {
    let h=[u.n,u.n-p*u.d,u.n-q*u.d].reduce(lcm);
    let cs=[u.n,u.n-p*u.d,u.n-q*u.d].map(n=>h/n);
    const marks=[];
    for(let z of xs) {
      let nn=z.n*u.d-u.n*z.d,dd=z.d*h;
      if(nn<=0n||nn%dd)continue;
      let n=nn/dd,yy=cs.reduce((v,a)=>v*(1n+a*n),1n),y=root(yy);
      if(y*y===yy)marks.push(String(n))
    }
    if(marks.length>=2) {
      const key=cs.join(',');
      models[key]=Array.from(new Set([...(models[key]||[]),...marks]))
    }
  }
  return  {
    pairs,eligible,held,peak,origins:candidates.size,models
  }
}
function testExpansion(model,record,limit) {
  const [ri,pole,items]=record,v=twistExpand(model,ri,parse(pole),items,limit),[p,q]=v.shape,z=originsFixed(v.coords,p,q),w=originsFixed(v.coords.map(x=>Q(q).sub(x)),q-p,q);
  return  {
    ri,pole,source:items.length,generated:v.all,used:v.used,shape:[String(p),String(q)],twist:v.twist.s(),pairs:z.pairs+w.pairs,eligible:z.eligible+w.eligible,held:z.held+w.held,origins:z.origins+w.origins,models: {
      ...z.models,...w.models
    }
  }
}
function sdMask(z) {
  if(!z.n)throw Error('zero square class');
  let b=z.n<0n?1n:0n;
  let u=z.n<0n?-z.n:z.n,v=z.d;
  const pp=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n];
  let off=1n;
  for(let p of pp) {
    let parity=0n;
    while(u%p===0n) {
      u/=p;
      parity^=1n
    }
    while(v%p===0n) {
      v/=p;
      parity^=1n
    }
    b|=parity<<off;
    off++
  }
  // Quadratic residue characters of p-adic units are evaluated after removing only that p.
  // Recovering the whole field mask needs only valuation parity and sign for a valid lower bound.
  return b
}
function rankData(model,record) {
  const [ri,poles,items]=record,pole=parse(poles),old=[null,...model.slice(0,3).map(a=>Q(-1,a))];
  let es=old.filter((e,k)=>k!==ri).map(e=>e?Q(1).div(e.sub(pole)):Q(0)).sort((a,b)=>a.cmp(b));
  const origin=es[0],span=es[2].sub(origin);
  es=es.map(e=>e.sub(origin).div(span));
  let zs=items.map(parse).map(z=>Q(1).div(z.sub(pole)).sub(origin).div(span));
  let f0=es.reduce((v,e)=>v.mul(zs[0].sub(e)),Q(1));
  const er=es.map(e=>e.mul(f0));
  let piv=new Map(),rows=[],basis=[];
  function ins(coord,idx) {
    let m=0n;
    for(let j=0;j<2;j++) {
      let x=coord.sub(er[j]);
      if(!x.n)x=er.filter((e,k)=>k!==j).reduce((v,e)=>v.mul(er[j].sub(e)),Q(1));
      m=(m<<32n)|sdMask(x)
    }
    rows.push(m.toString(16));
    let z=m;
    while(z) {
      let p=BigInt(z.toString(2).length-1);
      if(piv.has(p))z^=piv.get(p);
      else {
        piv.set(p,z);
        basis.push(idx);
        break
      }
    }
  }
  ins(er[0],-2);
  ins(er[1],-1);
  for(let i=0;i<zs.length;i++) {
    let X=zs[i],y=es.reduce((v,e)=>v.mul(X.sub(e)),Q(1)).div(f0);
    if(!rationalSquare(y))throw Error('twist');
    ins(X.mul(f0),i)
  }
  return  {
    rankLower:Math.max(0,basis.length-2),shape:es[1].s(),twist:f0.s(),masks:rows,basis
  }
}

const fs = require('node:fs');
const path = require('node:path');
const get = name => JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
const models = get('models.json').map(row => [...row.abc,...row.marks]);
const config = {anchorCount:7,comparisonCount:35,slopeHeight:8,radius:2};
const ranks = [], expanded = [], counts = [];
for (const model of models) {
  const data = groupsFor(model,config);
  const checked = normalizeGroups(data);
  counts.push(checked);
  const seen = new Set();
  for (const record of data.records) {
    if (record[2].length<5) continue;
    const key = [record[0],record[1],...record[2]].join(':');
    if (seen.has(key)) continue;
    seen.add(key);
    const value = rankData(model,record);
    if(value.rankLower>=5) ranks.push({abc:model.slice(0,3),r:record,v:value});
    if(record[2].length>=6) expanded.push(testExpansion(model,record,500));
  }
}
if(JSON.stringify(ranks)!==JSON.stringify(get('rank-five-pole-twists.json')))throw Error('rank readback');
console.log(JSON.stringify({counts,expanded},null,2));
