function realCyclotomic(n){
  function trimmed(a){while(a.length&&a[a.length-1]===0n)a.pop();return a;}
  const plus=(a,b,sign=1n)=>trimmed(Array.from({length:Math.max(a.length,b.length)},(_,i)=>BigInt(a[i]||0)+sign*BigInt(b[i]||0)));
  function times(a,b){if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0n);
    for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=BigInt(a[i])*BigInt(b[j]);return trimmed(c);}
  function divmod(a,b){const r=trimmed(a.map(BigInt)),q=Array(Math.max(0,r.length-b.length+1)).fill(0n);
    if(b.at(-1)!==1n)throw Error('nonmonic divisor');while(r.length>=b.length){const at=r.length-b.length,t=r.at(-1);q[at]=t;
      for(let j=0;j<b.length;j++)r[at+j]-=t*b[j];trimmed(r);}return [trimmed(q),r];}
  const phi=[null];
  for(let i=1;i<=2*n;i++){let p=Array(i+1).fill(0n);p[0]=-1n;p[i]=1n;
    for(let j=1;j<i;j++)if(i%j===0){const [q,r]=divmod(p,phi[j]);if(r.length)throw Error('bad factorization');p=q;}phi.push(p);}
  const cycl=phi[2*n],d=(cycl.length-1)/2;
  if(!Number.isInteger(d))throw Error('even degree required');
  let P=[cycl[d]],p0=[2n],p1=[0n,1n];
  for(let j=1;j<=d;j++){P=plus(P,p1.map(v=>cycl[d+j]*v));const next=plus(times([0n,1n],p1),p0,-1n);p0=p1;p1=next;}
  const reduce=a=>divmod(a,P)[1],mul=(a,b)=>reduce(times(a,b)),add=(a,b)=>reduce(plus(a,b)),sub=(a,b)=>reduce(plus(a,b,-1n));
  const cos=[[2n],[0n,1n]];for(let j=2;j<=2*n;j++)cos.push(sub(mul([0n,1n],cos[j-1]),cos[j-2]));
  if(cos[2*n].join(',')!=='2')throw Error('incorrect order');
  const ct=j=>cos[(j%(2*n)+2*n)%(2*n)]; return {P,ct,mul,add,sub};
}
function axisFinite(n,center,missing,p,budget) {
  const f=(x)=>(x%p+p)%p, pow=(a,e)=>{let v=1;while(e){if(e%2)v=v*a%p;a=a*a%p;e=Math.floor(e/2);}return v;};
  const roots=new Int32Array(p).fill(-1);for(let i=0;i<p;i++)roots[i*i%p]=i;
  let nr=2;while(roots[nr]!==-1)nr++;
  if(BigInt(nr+2)*BigInt(p-1)**2n>9007199254740991n)throw Error("nonexact extension-field products");
  const invNR=pow(nr,p-2),two=pow(2,p-2);
  const pair=(a,b)=>f(a)+p*f(b), add=(x,y)=>pair(x%p+y%p,Math.floor(x/p)+Math.floor(y/p));
  const sub=(x,y)=>pair(x%p-y%p,Math.floor(x/p)-Math.floor(y/p));
  const mul=(x,y)=>{const a=x%p,b=(x-a)/p,c=y%p,d=(y-c)/p;return pair(a*c+nr*b*d,a*d+b*c);};
  let gen=2,root,R;
  do{root=pow(gen++,(p-1)/(2*n));R=[1];for(let i=1;i<2*n;i++)R.push(R.at(-1)*root%p);}while(new Set(R).size!==2*n);
  const C=i=>{const j=(i%(2*n)+2*n)%(2*n);return f(R[j]+R[(2*n-j)%(2*n)]);};
  const vertices=Array.from({length:n},(_,i)=>i).filter(i=>i!==missing);
  const base=vertices.map(j=>({a:(2*j)%n,b:2*j>=n?p-1:1}));
  if(center)base.push({a:0,b:0});
  const old=Array.from({length:Math.floor(n/2)},(_,j)=>f(2-C(2*(j+1))));if(center)old.push(1);
  const pal=new Set(old);if(pal.size!==Math.floor(n/2)+(center?1:0)||pal.has(0))throw Error('bad palette prime');
  const squared=(u,v)=>sub(add(mul(u.b,u.b),mul(v.b,v.b)),mul(mul(u.b,v.b),C(u.a-v.a)));
  const exact=realCyclotomic(n),exactOld=Array.from({length:Math.floor(n/2)},(_,j)=>exact.sub([2],exact.ct(2*j+2)));if(center)exactOld.push([1]);
  const options=[],bad=[],stats={polynomials:0,coincident:0,double:0};
  for(let a=0;a<1;a++){
    const bins=[...new Set(vertices.map(j=>{const z=((a-2*j)%(2*n)+2*n)%(2*n);return Math.min(z,2*n-z);} ))];
    const seen=new Map(),seeds=[];
    function addQ(c,h,cc,hh){seeds.push({c,h,cc,hh});}
    for(const i of bins)for(let l=0;l<old.length;l++)
      addQ(C(i),f(1-old[l]),exact.ct(i),exact.sub([1],exactOld[l]));
    for(let l=0;l<old.length;l++)addQ(0,f(-old[l]),[],exact.sub([],exactOld[l]));
    for(const i of bins){const c=C(i);if(!c)throw Error('bad denominator');
      seeds.push({linear:true,b:pow(c,p-2),num:[1],den:exact.ct(i)});}
    const atRoot=(P,N,D)=>{
      if(P.linear)return exact.sub(exact.mul(N,P.den),exact.mul(P.num,D));
      return exact.add(exact.sub(exact.mul(N,N),exact.mul(exact.mul(P.cc,N),D)),exact.mul(P.hh,exact.mul(D,D)));
    };
    const unit=(z)=>z<0?[-1]:z?[1]:[];
    for(const [u,seed] of seeds.entries()){
      stats.polynomials++;let values=[];
      if(seed.linear)values=[seed.b];
      else {
        const delta=f(seed.c*seed.c-4*seed.h);
        const d=roots[delta]!==-1?pair(roots[delta],0):pair(0,roots[f(delta*invNR)]);
        if(mul(d,d)!==delta)throw Error('square root');
        if(!delta){stats.double++;if(exact.sub(exact.mul(seed.cc,seed.cc),exact.mul([4],seed.hh)).length)bad.push(['double',a,u]);}
        values=[...new Set([mul(add(seed.c,d),two),mul(sub(seed.c,d),two)])];
      }
      for(const b of values){
        if(b===0||b===1||b===p-1){const v=(b===p-1?-1:b);
          if(atRoot(seed,unit(v),[1]).length)bad.push(['base',a,u,b]);}
        if(!seen.has(b))seen.set(b,[]);
        for(const k of seen.get(b)){
          stats.coincident++;const prev=seeds[k];
          if(seed.linear){if(atRoot(prev,seed.num,seed.den).length)bad.push(['linear',a,u,k]);}
          else if(prev.linear){if(atRoot(seed,prev.num,prev.den).length)bad.push(['linear',a,u,k]);}
          else {const N=exact.sub(prev.hh,seed.hh),D=exact.sub(prev.cc,seed.cc);
            if(!D.length){if(N.length)bad.push(['parallel',a,u,k]);}
            else if(atRoot(seed,N,D).length)bad.push(['pair',a,u,k]);}
        }
        seen.get(b).push(u);
      }
    }
    for(const b of seen.keys()){
      if(!b||base.some(v=>v.a===a&&v.b===b))continue;
      const site={a,b}, coords=base.map(v=>squared(site,v));
      const novel=[...new Set(coords.filter(q=>!pal.has(q)))];if(novel.length<=budget)options.push({...site,novel});
    }
  }
  if(!center){const site={a:0,b:0};const novel=[...new Set(base.map(v=>squared(v,site)).filter(x=>!pal.has(x)))];if(novel.length<=budget)options.push({...site,novel});}
  return {n,p,budget,root,nr,base,pal,squared,options,bad,stats};
}
function polygonClique(r,target) {
  const repr=v=>[...v].sort((a,b)=>a-b).join(','),full=new Map();
  const weak=r.options.filter(v=>v.novel.length<r.budget);
  for(const opt of r.options)if(opt.novel.length===r.budget)full.set(repr(opt.novel),new Set(opt.novel));
  let bound=weak.length,worst=0,graphs=0,branches=0;const hist={};
  for(const P of full.values()){
    const group=r.options.filter(v=>v.novel.every(q=>P.has(q)));
    worst=Math.max(worst,group.length);
    const edge=group.map((q,i)=>new Set(group.map((s,j)=>(j!==i&&(r.pal.has(r.squared(q,s))||P.has(r.squared(q,s))))?j:-1).filter(j=>j>=0)));
    let best=0;
    function visit(pool,used){
      branches++;best=Math.max(best,used);
      for(let i=0;i<pool.length;i++){
        if(used+pool.length-i<=best)break;
        const q=pool[i];visit(pool.slice(i+1).filter(v=>edge[q].has(v)),used+1);
      }
    }
    visit(group.map((_,i)=>i),0);graphs++;bound=Math.max(bound,best);hist[best]=(hist[best]||0)+1;
  }
  return {n:r.n,p:r.p,nonzeroCandidates:r.options.filter(x=>x.b!==0).length,candidates:r.options.length,
    resultants:r.stats,weakCandidates:weak.length,fullPalettes:graphs,largestGroup:worst,largestPossibleExtension:bound,
    totalSitesUpper:r.base.length+bound,searchNodes:branches,maxCliqueHistogram:hist,collisions:r.bad.length};
}
function observerGrid(n,p,kind){const pw=(a,e)=>{let x=1;while(e){if(e%2)x=x*a%p;a=a*a%p;e>>=1}return x};let g=2,R;while(true){const a=pw(g++,(p-1)/n);R=[1];for(let k=1;k<n;k++)R.push(R.at(-1)*a%p);if(new Set(R).size===n)break;}const w=new Uint8Array(p);for(let j=1;j<=Math.floor(n/2);j++)w[(2-R[j]-R[n-j]+2*p)%p]=1;if(kind)w[1]=1;let top=0,high=[];for(let u=0;u<p;u++)for(let v=0;v<p;v++){if(u===0&&v===0||R.some((r,i)=>u===r&&v===R[(n-i)%n]))continue;let count=0;for(let j=0;j<n;j++)count+=w[((u-R[j])*(v-R[(n-j)%n])%p+p)%p];if(count>=Math.floor(n/2))high.push([u,v,count]);top=Math.max(top,count)}return {n,p,top,high:high.slice(0,3),many:high.length}}
function isPrime(n){for(let i=2;i*i<=n;i++)if(n%i===0)return false;return n>=2;}

function pinTriples(n){
 const K=realCyclotomic(n),{add,sub,mul}=K,t=(n-1)/2,c=K.ct(2),delta=sub([4],mul(c,c)),Z=[],one=[1],two=[2];
 const U=[[],[1]];for(let j=2;j<n;j++)U.push(sub(mul(c,U[j-1]),U[j-2]));
 const A=Array.from({length:n},(_,j)=>sub(two,K.ct(2*j))),B=U.map(x=>sub(Z,x));
 const old=Array.from({length:t},(_,j)=>A[j+1]).concat([one]);let triples=0,geometric=0,nonaxial=0,largest=0,unresolved=0;
 for(let j=1;j<n;j++)for(let k=j+1;k<n;k++){
  const H=sub(mul(A[j],B[k]),mul(B[j],A[k]));if(!H.length)throw Error('singular triangle');
  const HH=mul(H,H);
  for(const l0 of old)for(const lj of old)for(const lk of old){triples++;
   const a=sub(lj,l0),b=sub(lk,l0),x=sub(mul(a,B[k]),mul(b,B[j])),v=sub(mul(A[j],b),mul(A[k],a));
   const dx=sub(x,H);
   if(add(mul(delta,sub(mul(dx,dx),mul(l0,HH))),mul(v,v)).length)continue;
   geometric++;
   const spokes=A.map((a,i)=>add(mul(H,l0),add(mul(a,x),mul(B[i],v))).join(','));
   if(new Set(spokes).size!==n)continue;nonaxial++;
   const olds=new Set(old.map(x=>mul(H,x).join(',')));
   const hits=spokes.filter(x=>olds.has(x)).length;largest=Math.max(largest,hits);if(hits>=t)unresolved++;
  }
 }return {n,triples,geometric,nonaxial,maxOldAmongNonaxialTriples:largest,unresolved};
}

function twoPins(n) {
 const K=realCyclotomic(n),{add,sub,mul}=K,t=(n-1)/2,c=K.ct(2),delta=sub([4],mul(c,c)),old=Array.from({length:t},(_,j)=>sub([2],K.ct(2*j+2))).concat([[1]]);
 const U=[[],[1]];for(let j=2;j<n;j++)U.push(sub(mul(c,U[j-1]),U[j-2]));
 const C=U.map((_,j)=>K.ct(2*j)),A=C.map(z=>sub([2],z)),B=U.map(z=>sub([],z));
 let cases=0,passing=0,nonaxial=0,unresolved=0;
 for(let j=1;j<n;j++)for(const l0 of old)for(const lj of old){
  const eqs=old.map(r=>[[2],[],sub(add([1],r),l0)]).concat(C.map((v,i)=>[v,U[i],[1]]));
  for(const [a,b,r] of eqs){cases++;
   const H=sub(mul(A[j],b),mul(B[j],a));if(!H.length)throw Error('parallel reconstruction');
   const HH=mul(H,H),h=sub(lj,l0),x=sub(mul(h,b),mul(B[j],r)),v=sub(mul(A[j],r),mul(h,a)),dx=sub(x,H);
   if(add(mul(delta,sub(mul(dx,dx),mul(l0,HH))),mul(v,v)).length)continue;passing++;
   const spokes=A.map((w,i)=>add(mul(H,l0),add(mul(w,x),mul(B[i],v))).join(','));
   if(new Set(spokes).size<n)continue;nonaxial++;
   const pal=new Set(old.map(w=>mul(H,w).join(',')));for(const s of spokes)pal.add(s);
   pal.add(add(mul(H,sub(l0,[1])),mul([2],x)).join(','));if(pal.size<=n+1)unresolved++;
  }
 }return {n,cases,passing,nonaxial,unresolved};
}

function orbitAudit(n,p,model){
  const k=(n+1)/2, row=model??axisFinite(n,true,-1,p,k);
  if(row.bad.length)return {n,p,bad:row.bad.length};
  const groups=row.options.map(v=>new Set(v.novel)),full=new Map(),weak=[],hist={};
  let compat=0;
  for(const g of groups){hist[g.size]=(hist[g.size]||0)+1;
    if(g.size===k){const key=[...g].sort((a,b)=>a-b).join(',');compat+=full.get(key)||0;full.set(key,1+(full.get(key)||0));}
    else weak.push(g);
  }
  for(let j=0;j<weak.length;j++)for(const h of groups){const g=weak[j];if(h===g||h.size<k&&weak.indexOf(h)<j)continue;
    let use=h.size;for(const v of g){if(!h.has(v))use++;if(use>k)break;}if(use<=k)compat++;
  }
  return {n,p,seedEquations:row.stats.polynomials,commonResidueRoots:row.stats.coincident,
    repeatedRootChecks:row.stats.double,signedRadialCandidates:groups.length,spokePaletteSizes:hist,
    compatibleDifferentRadialParameters:compat,bad:0};
}

function boundedFrequencies(w) {
  const n=w.n,base=new Map(),rows=[];
  function increment(map,d,c){map.set(d,(map.get(d)||0)+c);}
  for(let j=0;j<w.base.length;j++)for(let i=0;i<j;i++)increment(base,w.squared(w.base[i],w.base[j]),1);
  let minimum=null,total=0;
  for(const site of w.options) {
    if(site.a!==0)throw Error('only one oriented real-axis representative per orbit');
    const cross=new Map(),internal=new Map();
    for(const v of w.base)increment(cross,w.squared(site,v),1);
    for(let j=1;j<=(n-1)/2;j++)increment(internal,w.squared(site,{a:2*j,b:site.b}),1);
    const labels=[...new Set([...base.keys(),...cross.keys(),...internal.keys()])];
    const terms=labels.map(d=>[base.get(d)||0,cross.get(d)||0,internal.get(d)||0]);
    for(let k=1;k<=n;k++){
      let rare=0;
      for(const [a,b,c] of terms)if((a>0||b>0||2*k>n&&c>0)&&a+k*(b+c)<=n+1+k)rare++;
      total++;minimum=Math.min(minimum??rare,rare);
      if(rare<2)rows.push([site.b,k,rare]);
    }
  }
  return {tested:total,guaranteedRare:minimum,unresolved:rows.length};
}

const inputs=[[5,10061,null],[7,10039,43],[9,10009,null],[11,10099,67],[13,20021,79],[15,12211,61],[17,13669,103],[19,15277,191],[21,16843,127],[23,18539,139],[25,20051,101],[27,22303,109],[29,24419,233],[31,25793,311],[33,26863,199],[35,28631,211],[37,30859,149],[39,1100503,157],[41,33703,739],[43,35863,173],[45,37171,181],[47,500363,283],[49,2100239,197],[51,500107,307],[53,500321,743],[55,500501,331],[57,2100451,229],[59,1101649,709],[61,1100441,367],[63,500473,379],[65,53951,521],[67,1100543,269],[69,500113,277],[71,2100181,569]];
const answer=[];
for(const [n,radialPrime,gridPrime] of inputs){
  if(!isPrime(radialPrime)||(radialPrime-1)%(2*n))throw Error('invalid radial prime');
  let offAxis;
  if(gridPrime!==null){
    if(!isPrime(gridPrime)||(gridPrime-1)%n)throw Error('invalid Cartesian prime');
    offAxis=observerGrid(n,gridPrime,true);
    if(offAxis.top>=(n-1)/2)throw Error('nonaxial reconstruction survives');
  }else {
    offAxis={triple:pinTriples(n)};
    if(n===5)offAxis.two=twoPins(n);
    if(offAxis.triple.unresolved||offAxis.two?.unresolved)throw Error('exact nonaxial observer survives');
  }
  const model=axisFinite(n,true,-1,radialPrime,(n+1)/2),orbits=orbitAudit(n,radialPrime,model);
  if(orbits.bad||orbits.compatibleDifferentRadialParameters)throw Error('different radial parameters survive');
  const frequencies=boundedFrequencies(model);
  if(frequencies.unresolved)throw Error('rare-frequency bounds fail');
  answer.push({n,offAxis,orbits,frequencies});
}
console.log(JSON.stringify(answer,null,2));
