import {cyclotomic} from '../../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs';
import {splitField} from '../split-field.mjs';
import {fastInverse} from '../rank-one-towers/chart.mjs';

function certifyRealOrder(M, K) {
    const scale = 10n ** 60n;

    function at(k) {
      let l = 0n,
        h = 0n,
        t = k;
      for (let i = 0; i < 110; i++) {
        const v = scale / (t * BigInt(2 * i + 1));
        if (i % 2) {
          l -= v + 1n;
          h -= v
        } else {
          l += v;
          h += v + 1n
        }
        t *= k * k
      }
      return [l - 1n, h + 1n]
    }
    const a = at(5n),
      b = at(239n),
      l = 16n * a[0] - 4n * b[1],
      h = 16n * a[1] - 4n * b[0],
      pi = (l + h) / 2n;
    if (h - l > 3000n) throw Error('pi');

    function cosine(i) {
      const k = Math.min(i, M - i),
        pos = 4 * k <= M;
      const x = pi * BigInt(pos ? 2 * k : M - 2 * k) / BigInt(M);
      let term = scale,
        v = scale;
      for (let j = 1; j <= 60; j++) {
        term = term * x * x / (scale * scale * BigInt(2 * j * (2 * j - 1)));
        v += j % 2 ? -term : term
      }
      return pos ? v : -v
    }
    const c = Array.from({
      length: K.D
    }, (_, i) => cosine(i));
    return function sign(v) {
      if (K.eq(v, K.zero)) return 0;
      let s = 0n,
        e = 0n;
      for (let j = 0; j < v.v.length; j++) {
        s += c[j] * v.v[j];
        e += (v.v[j] < 0n ? -v.v[j] : v.v[j]) * 8192n
      }
      if (s > e) return 1;
      if (s < -e) return -1;
      throw Error('unresolved algebraic sign')
    }
  }

function pureSecondMax(cyclotomic,fastInverse,realSign,report,mode){
  const K=fastInverse(cyclotomic(120)),{one,zero,add,sub,mul,inv,eq,abs2,key,z}=K,bar=x=>K.sigma(x,-1),scale=(x,n)=>K.rat(x.v,x.d*BigInt(n)),N=120,gcd=(a,b)=>b?gcd(b,a%b):a;
  const sites=new Map();function place(x,tag){const k=key(x);if(!sites.has(k))sites.set(k,{x,labels:[]});sites.get(k).labels.push(tag)}
  place(zero,'0');place(one,'1');place(scale(one,2),'center');
  for(let j=0;j<N;j++){const a=z(j),w=scale(add(one,a),2);place(w,'circle-'+j);place(scale(add(w,bar(w)),2),'abscissa-'+j);}
  const small=Array.from({length:N-1},(_,i)=>i+1);
  const near=i=>Math.min((i%N+N)%N,(N-(i%N)+N)%N);
  for(const l of small)for(let j=0;j<N;j++){
    const t=(2*j-l+N*2)%N;if(!K.U.every(k=>near(k*t)<near(k*l)))continue;
    const a=z(j),lam=z(l),v=scale(add(one,K.div(sub(a,mul(lam,bar(a))),sub(one,lam))),2);
    if(!eq(v,bar(v)))throw Error('nonreal recovered abscissa');place(v,'other-real');
  }
  const low=Array.from({length:N},(_,i)=>i).filter(i=>[2,3,4,5].includes(N/gcd(i,N)));
  for(let j=0;j<N;j++)if([6,10].includes(N/gcd(j,N))){
    const w=inv(add(one,z(j)));place(w,'exception-'+j);
    for(const i of low){const lam=z(i),v=K.div(sub(w,mul(lam,bar(w))),sub(one,lam));if(!eq(v,bar(v)))throw Error('nonreal bisector');place(v,'recovered-exception')}
  }
  const pt=[...sites.values()];if(!eq(pt[0].x,zero)||!eq(pt[1].x,one))throw Error('pins');report('raw pool',pt.length);
  const sense=realSign(N,K),lensCache=new Map(),normCache=new Map(),qmap=new Map(),ql=[],norms=[],value=[];
  if(mode==='diamond'){  const C=inv(sub(one,z(40))),D=bar(C),pins=[zero,one,C,D],accepted=[];
  for(const row of pt){if(pins.some(u=>eq(u,row.x)))continue;
    let ok=true;for(const u of pins){const w=sub(row.x,u),r=inv(w),q=abs2(w);if(r.d!==1n||!K.rootKeys.has(key(mul(w,bar(r))))||!K.U.every(k=>sense(K.sigma(sub(one,q),k))>0)){ok=false;break}const n=K.U.reduce((v,k)=>mul(v,K.sigma(r,k)),one);if(n.v[0]**2n < 3n**BigInt(K.D)||eq(q,K.rat(one.v,3n))){ok=false;break}}if(!ok)continue;
    const x=mul(K.cn(3),row.x),h1=sense(sub(abs2(sub(x,one)),one)),h2=sense(sub(abs2(sub(x,K.cn(2))),one));
    accepted.push({tag:row.labels[0],onReal:eq(row.x,bar(row.x)),onVertical:eq(add(row.x,bar(row.x)),one),h1,h2,point:key(row.x),inside:(h1<=0||h2<=0)});
  }
  return {checked:pt.length,accepted:accepted.length,inside:accepted.filter(x=>x.inside).length,sites:accepted};
  }
  function lenId(u){const q=abs2(u),id=key(q);if(qmap.has(id))return qmap.get(id);
    const i=ql.length;ql.push(q);qmap.set(id,i);
    const nm=K.U.reduce((a,k)=>mul(a,K.sigma(q,k)),one);
    if(nm.v.slice(1).some(x=>x!==0n))throw Error('norm');
    norms.push(nm.v[0].toString()+'/'+nm.d.toString());return i;
  }
  function admissible(u,strict){const q=abs2(u),k=key(q);if(eq(q,one))return !strict;
    if(!lensCache.has(k)){const diff=sub(one,q);lensCache.set(k,K.U.every(i=>sense(K.sigma(diff,i))>=0))}if(!lensCache.get(k))return false;
    const r=inv(u);return r.d===1n&&K.rootKeys.has(key(mul(u,bar(r))));
  }
  const ids=[0,1];for(let i=2;i<pt.length;i++)if(admissible(pt[i].x,true)&&admissible(sub(one,pt[i].x),true))ids.push(i);
  const dId=lenId(one);
  const pairs=Array.from({length:ids.length},()=>new Int32Array(ids.length).fill(-1));
  for(let i=0;i<ids.length;i++)for(let j=0;j<i;j++){const u=sub(pt[ids[i]].x,pt[ids[j]].x);if(admissible(u,false))pairs[i][j]=pairs[j][i]=lenId(u)}
  report('vertices after pins',ids.length);
  function cmp(a,b){return sense(sub(ql[a],ql[b]))}
  const card=ids.length,all=[],tally={},seen=new Set(),tested=new Set(),delta=new Set(Array.from(pairs[0]).filter(k=>k>=0&&k!==dId));
  for(const d of delta){const dk=norms[d];const okay=k=>k>=0&&(k===dId||(norms[k]===dk&&cmp(k,d)<=0));
    const rel=ql.map((q,k)=>okay(k));
    const active=Array.from({length:card},(_,i)=>i).filter(i=>i<2||rel[pairs[i][0]]&&rel[pairs[i][1]]);
    let reached=new Set([0]),front=[0];while(front.length){const next=[];for(const x of front)for(const y of active)if(!reached.has(y)&&pairs[x][y]===d){next.push(y);reached.add(y)}front=next}
    if(!reached.has(1)||reached.size<4)continue;let visits=0;
    function visit(A,C){visits++;
      const edges=[];for(let i=1;i<A.length;i++)for(let j=0;j<i;j++)if(pairs[A[i]][A[j]]===d)edges.push([j,i]);
      if(edges.length>A.length){
        let rr=new Set([0]),st=[0];while(st.length){const i=st.pop();for(const [j,k] of edges){const t=j===i?k:k===i?j:-1;if(t>=0&&!rr.has(t)){rr.add(t);st.push(t)}}}
        if(rr.size===A.length){const coords=A.map(i=>pt[ids[i]].labels[0]),k=coords.join(',')+':'+d;if(!seen.has(k)){seen.add(k);all.push({sites:coords,dSquared:key(ql[d]),norm:dk,edges:edges.length,vertexCount:A.length});tally[A.length]=(tally[A.length]||0)+1}}
      }
      for(let i=0;i<C.length;i++){const x=C[i];visit([...A,x],C.slice(i+1).filter(y=>rel[pairs[x][y]]))}
    }
    visit([0,1],active.filter(i=>i>=2&&reached.has(i)));
    tested.add(d);
  }
  return {raw:pt.length,eligible:card,candidateSpokeLabels:delta.size,connectedLabels:tested.size,positive:tally,models:all};
}

function isolatedObserverTriples(K,S){
  const n=420,p=S.p,ph=S.phase,ix=x=>(x%n+n)%n,mod=x=>(x%p+p)%p;
  const si=k=>ph[ix(k)],s=mod(si(n/3)-si(-n/3)),by=new Map(),seen=new Set();
  for(let v=0;v<n;v++){const f=mod(s*(si(v)-si(-v)));if(!by.has(f))by.set(f,[]);by.get(f).push(v)}
  let pairs=0,joins=0,tested=0;const exact=[];
  const rt=K.sub(K.z(n/3),K.z(-n/3));
  for(let a=0;a<n;a++)for(let b=0;b<n;b++){pairs++;const t=mod(si(b)+si(-b)-si(a)-si(-a));for(const v of by.get(t)||[]){joins++;
    const X=ix(a+b),Y=ix(b+v),Z=ix(a+v),gap=ix(a-b);
    if([0,n/3,2*n/3].includes(X)||[0,n/3,2*n/3].includes(gap))continue;
    const id=[X,Y,Z].join(',');if(seen.has(id))continue;seen.add(id);tested++;
    const val=K.add(K.sub(K.add(K.z(a),K.z(-a)),K.add(K.z(b),K.z(-b))),K.mul(rt,K.sub(K.z(v),K.z(-v))));
    if(K.eq(val,K.zero))exact.push([X,Y,Z]);
  }}
  if(exact.length)throw Error('unexpected isolated observer');
  return {n,p,unitPairs:pairs,joins,exactTargets:tested,otherTriples:exact};
}

const run=mode=>pureSecondMax(cyclotomic,fastInverse,certifyRealOrder,()=>{},mode);
console.log(JSON.stringify({secondLargest:run('second'),axial:run('diamond'),observers:isolatedObserverTriples(cyclotomic(420),splitField(420,16))},null,2));
