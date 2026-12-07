function realCyclotomic(n) {
  const trim = p => { const v=p.slice(); while(v.length&&v.at(-1)===0)v.pop(); return v; };
  const sum=(a,b,sign=1)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+sign*(b[i]||0)));
  const product=(a,b)=>{if(!a.length||!b.length)return [];const v=Array(a.length+b.length-1).fill(0);
    for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]+=a[i]*b[j];return trim(v);};
  function divmod(a,b){let v=trim(a),u=Array(Math.max(0,v.length-b.length+1)).fill(0);
    if(b.at(-1)!==1)throw Error('expected monic divisor');
    while(v.length>=b.length){const k=v.length-b.length,t=v.at(-1);u[k]=t;for(let i=0;i<b.length;i++)v[k+i]-=t*b[i];v=trim(v);}
    return [trim(u),v];}
  const cyclo=[];
  for(let m=1;m<=2*n;m++){let p=Array(m+1).fill(0);p[0]=-1;p[m]=1;
    for(let d=1;d<m;d++)if(m%d===0){const [q,r]=divmod(p,cyclo[d]);if(r.length)throw Error('cyclotomic factor');p=q;}
    cyclo[m]=p;}
  const raw=cyclo[2*n],dim=(raw.length-1)/2;
  if(!Number.isInteger(dim))throw Error('real field dimension');
  let P=[raw[dim]],prev=[2],cur=[0,1];
  for(let j=1;j<=dim;j++){P=sum(P,cur.map(x=>raw[dim+j]*x));const next=sum(product([0,1],cur),prev,-1);prev=cur;cur=next;}
  const red=p=>{const r=divmod(p,P)[1];if(r.some(x=>!Number.isSafeInteger(x)))throw Error('field overflow');return r;};
  const mul=(a,b)=>red(product(a,b)),add=(a,b)=>red(sum(a,b)),sub=(a,b)=>red(sum(a,b,-1));
  const cos=[[2],[0,1]];
  for(let j=2;j<=2*n;j++)cos.push(sub(mul([0,1],cos[j-1]),cos[j-2]));
  if(cos[2*n].join(',')!=='2')throw Error('root-of-unity period');
  const ct=k=>cos[((k%(2*n))+2*n)%(2*n)];
  // Compute an exact inverse numerator and denominator with rational Gaussian elimination.
  // The integer P represents the real subfield of the primitive 2n-th cyclotomic field.
  const inversion=new Map();
  function inv(a){
    const key=a.join(',');if(inversion.has(key))return inversion.get(key);
    if(!a.length)throw Error('zero divisor');
    const abs=x=>x<0n?-x:x;
    const gcd=(x,y)=>y===0n?abs(x):gcd(y,x%y);
    const frac=(x,y)=>{if(y===0n)throw Error('zero denominator');const g=gcd(x,y)*(y<0n?-1n:1n);return [x/g,y/g];};
    const plus=(u,v,s)=>frac(u[0]*v[1]+s*v[0]*u[1],u[1]*v[1]);
    const times=(u,v)=>frac(u[0]*v[0],u[1]*v[1]);
    const cols=Array.from({length:dim},(_,j)=>mul(a,[...Array(j).fill(0),1]));
    const M=Array.from({length:dim},(_,i)=>[...cols.map(c=>[BigInt(c[i]||0),1n]),[i===0?1n:0n,1n]]);
    for(let j=0;j<dim;j++){let p=j;while(p<dim&&M[p][j][0]===0n)p++;if(p===dim)throw Error('singular cyclotomic element');
      [M[p],M[j]]=[M[j],M[p]];const h=M[j][j];M[j]=M[j].map(e=>times(e,frac(h[1],h[0])));
      for(let t=0;t<dim;t++)if(j!==t){const v=M[t][j];M[t]=M[t].map((w,i)=>plus(w,times(v,M[j][i]),-1n));}
    }
    const vec=M.map(r=>r[dim]);let den=1n;for(const [_,v] of vec)den=den*v/gcd(den,v);
    const p=trim(vec.map(([u,v])=>Number(u*(den/v)))), d=Number(den);
    if(!Number.isSafeInteger(d)||p.some(x=>!Number.isSafeInteger(x))||mul(a,p).join(',')!==String(d))throw Error('invalid exact inverse');
    const res=[p,d];inversion.set(key,res);return res;
  }
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function rat(p,d){const v=trim(p);let g=Math.abs(d);for(const t of v)g=gcd(t,g);g*=d<0?-1:1;return {p:v.map(t=>t/g),d:d/g};}
  const quotient=(a,b)=>{const [u,d]=inv(b);return rat(mul(a,u),d);};
  return {P,ct,mul,add,sub,quotient,rat};
}
function axisFinite(n,center,missing,p,budget) {
  const f=(x)=>(x%p+p)%p, pow=(a,e)=>{let v=1;while(e){if(e%2)v=v*a%p;a=a*a%p;e=Math.floor(e/2);}return v;};
  const roots=new Int32Array(p).fill(-1);for(let i=0;i<p;i++)roots[i*i%p]=i;
  let nr=2;while(roots[nr]!==-1)nr++;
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
  const pal=new Set(old);if(pal.size!==7||pal.has(0))throw Error('bad palette prime');
  const squared=(u,v)=>sub(add(mul(u.b,u.b),mul(v.b,v.b)),mul(mul(u.b,v.b),C(u.a-v.a)));
  const exact=realCyclotomic(n),exactOld=Array.from({length:Math.floor(n/2)},(_,j)=>exact.sub([2],exact.ct(2*j+2)));if(center)exactOld.push([1]);
  const options=[],bad=[],stats={polynomials:0,coincident:0,double:0};
  for(let a=0;a<n;a++){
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
function observerGrid(n,p,kind){const pw=(a,e)=>{let x=1;while(e){if(e%2)x=x*a%p;a=a*a%p;e>>=1}return x};let g=2,R;while(true){const a=pw(g++,(p-1)/n);R=[1];for(let k=1;k<n;k++)R.push(R.at(-1)*a%p);if(new Set(R).size===n)break;}const w=new Uint8Array(p);for(let j=1;j<=Math.floor(n/2);j++)w[(2-R[j]-R[n-j]+2*p)%p]=1;if(kind)w[1]=1;let top=0,high=[];for(let u=0;u<p;u++)for(let v=0;v<p;v++){if(u===0&&v===0||R.some((r,i)=>u===r&&v===R[(n-i)%n]))continue;let count=0;for(let j=0;j<n;j++)count+=w[((u-R[j])*(v-R[(n-j)%n])%p+p)%p];if(count>=7)high.push([u,v,count]);top=Math.max(top,count)}return {n,p,top,high:high.slice(0,3),many:high.length}}
function isPrime(n){for(let i=2;i*i<=n;i++)if(n%i===0)return false;return n>=2;}

const nonaxial=observerGrid(13,859,true);
if(nonaxial.top!==2)throw Error('unexpected three-old-spoke observer');
const axial=[20021,22153,22283,22543,22621].map(p=>{
 if(!isPrime(p)||(p-1)%26)throw Error('bad splitting prime');
 const data=axisFinite(13,true,-1,p,7);
 if(data.bad.length)throw Error('lost a characteristic-zero site');
 return polygonClique(data,15);
});
console.log(JSON.stringify({nonaxial,axial},null,2));
