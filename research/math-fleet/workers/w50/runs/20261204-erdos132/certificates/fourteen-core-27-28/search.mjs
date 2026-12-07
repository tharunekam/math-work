import {readFileSync} from 'node:fs';
const d=JSON.parse(readFileSync(new URL('../finite-sixteen-catalogue/lattice-shapes.json',import.meta.url),'utf8'));
function quadraticObservers(base,budget) {
  const old=[1,3,4,7,9,12,13], q=(x,y)=>x*x+x*y+y*y, gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const points=new Map();
  const normalized=(s,a,b,c,d,e)=>{
    let g=[a,b,c,d,e].reduce(gcd,0)*(e<0?-1:1);
    return [s,a/g,b/g,c/g,d/g,e/g];
  };
  function squarefree(k){
    if(!k)return [0,0];
    let sf=k,factor=1;
    for(let j=2;j*j<=sf;j++)while(sf%(j*j)===0){sf/=j*j;factor*=j;}
    return [sf,factor];
  }
  function put(p){points.set(p.join(','),p);}
  for(let i=0;i<base.length;i++)for(let j=0;j<i;j++) {
    const [a,b]=base[i],[c,d]=base[j],u=c-a,v=d-b,L=q(u,v);
    for(const f of old)for(const g of old){const T=f-g+L,H=4*L*f-T*T;if(H<0)continue;
      const [s,k]=squarefree(3*H),z=6*L;
      for(const sign of [-1,1]){
        const X=a*z+3*T*u, Y=b*z+3*T*v, U=-sign*k*(u+2*v),V=sign*k*(2*u+v);
        put(s<=1?normalized(0,X+U,0,Y+V,0,z):normalized(s,X,U,Y,V,z));
      }
    }
    for(let t=0;t<j;t++){
      const [x,y]=base[t],A=2*u+v,B=u+2*v,C=2*(x-a)+(y-b),D=(x-a)+2*(y-b),det=A*D-B*C;
      if(det){const g=q(c,d)-q(a,b),h=q(x,y)-q(a,b);put(normalized(0,g*D-B*h,0,A*h-g*C,0,det));}
    }
  }
  const oldSet=new Set(old.map(x=>'0:'+x+',0,1'));
  function toLattice(p,v){
    const [s,x,y,z,w,e]=p, a=x-v[0]*e, b=z-v[1]*e;
    const X=q(a,b)+s*q(y,w),Y=(2*a+b)*y+(a+2*b)*w,D=e*e,g=gcd(gcd(X,Y),D);
    return (Y?s:0)+':'+[X/g,Y/g,D/g].join(',');
  }
  const surviving=[];
  for(const p of points.values()){
    const rows=base.map(v=>toLattice(p,v)), tally=new Map();let present=0;
    for(const v of rows){if(oldSet.has(v))present++;else tally.set(v,1+(tally.get(v)||0));}
    const frequencies=[...tally.values()].sort((a,b)=>b-a);
    if(present+frequencies.slice(0,budget).reduce((a,b)=>a+b,0)>=14)surviving.push({p,rows});
  }
  const cores=[];
  for(let mask=0;mask<1<<base.length;mask++){
    const ids=base.map((_,i)=>i).filter(i=>(mask>>i)&1);if(ids.length!==14)continue;
    const core=ids.map(i=>base[i]),pal=new Set();
    for(let j=0;j<14;j++)for(let i=0;i<j;i++)pal.add(q(core[i][0]-core[j][0],core[i][1]-core[j][1]));
    if(pal.size!==7||[...pal].some(x=>!old.includes(x)))continue;
    const options=surviving.filter(({p,rows})=>!ids.some(i=>rows[i]==='0:0,0,1')&&
      new Set(ids.map(i=>rows[i]).filter(x=>!oldSet.has(x))).size<=budget).map(x=>x.p);
    cores.push({core,options});
  }
  return {raw:points.size,surviving:surviving.length,cores};
}
function fourRadicalMetric() {
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function vector(s,x,y){const i=[0,2,3,6].indexOf(s);if(i<0)throw Error('unexpected quadratic field');const a=[x,0,0,0];a[i]+=y;return a;}
  function mult(a,b){const c=[0,0,0,0];for(let i=0;i<4;i++)for(let j=0;j<4;j++){const v=i&j;c[i^j]+=a[i]*b[j]*(v&1?2:1)*(v&2?3:1);}return c;}
  function squared(P,Q) {
    const A=vector(P[0],P[1],P[2]),B=vector(P[0],P[3],P[4]),C=vector(Q[0],Q[1],Q[2]),D=vector(Q[0],Q[3],Q[4]);
    const x=A.map((v,i)=>v*Q[5]-C[i]*P[5]),y=B.map((v,i)=>v*Q[5]-D[i]*P[5]);
    const xx=mult(x,x),xy=mult(x,y),yy=mult(y,y),den=(P[5]*Q[5])**2;
    const z=xx.map((v,i)=>v+xy[i]+yy[i]);
    if(!Number.isSafeInteger(den)||[...xx,...xy,...yy,...z].some(v=>!Number.isSafeInteger(v)))throw Error('radical arithmetic overflow');
    const g=z.reduce(gcd,den);return z.map(v=>v/g).join(',')+'/'+(den/g);
  }
  return squared;
}
function asHighData(quadratic) {
  const squared=fourRadicalMetric(), known=new Map();
  const cached=(x,y)=>{const a=x.join(','),b=y.join(','),k=a<b?a+';'+b:b+';'+a;
    if(!known.has(k))known.set(k,squared(x,y));return known.get(k);};
  const all=quadratic.cores.map(s=>({core:s.core.map(([a,b])=>[0,a,0,b,0,1]),options:s.options.map(site=>({site}))}));
  const palette=new Set([1,3,4,7,9,12,13].map(n=>n+',0,0,0/1'));
  return {squared:cached,all,palette};
}
function paletteCensus(data, extraLimit, target, maxN) {
  const totals={};for(let n=target;n<=maxN;n++)totals[n]={marked:0,minRare:null,minPeak:null,maxPeak:null};
  let branches=0,pruned=0;
  const fits=(mask,allow)=>{let used=0;for(let m=mask;m;m&=m-1n)if(++used>allow)return -1;return used;};
  for(const {core,options} of data.all) {
    const sites=core.concat(options.map(v=>v.site)), ids=new Map([...data.palette].map((x,i)=>[x,i]));
    const key=d=>ids.has(d)?ids.get(d):(ids.set(d,ids.size),ids.size-1);
    const dist=sites.map((p,i)=>sites.slice(0,i).map(q=>key(data.squared(p,q))));
    const bits=Array.from({length:ids.size},(_,i)=>i<7?0n:1n<<BigInt(i-7));
    const h=core.length, freq=new Int16Array(ids.size), chosen=core.map((_,i)=>i);
    for(let j=0;j<h;j++)for(const s of dist[j])freq[s]++;
    const initial=options.map((_,k)=>{const j=k+h;return {j,mask:dist[j].slice(0,h).reduce((s,x)=>s|bits[x],0n)};});
    function visit(pending, P, free) {
      branches++;
      const n=chosen.length;
      if(n>=target){const t=totals[n];t.marked++;let rare=0,peak=0;
        for(const f of freq)if(f){if(f<=n)rare++;peak=Math.max(f,peak);}
        t.minRare=Math.min(t.minRare??rare,rare);t.minPeak=Math.min(t.minPeak??peak,peak);t.maxPeak=Math.max(t.maxPeak??peak,peak);
      }
      if(n===maxN)return;
      const required=Math.max(0,target-n-1);
      for(let i=0;i<pending.length;i++){
        if(pending.length-i-1<required)break;
        const {j,mask}=pending[i],extension=mask&~P;
        const spent=fits(extension,free);if(spent<0)continue;
        const Q=P|mask,room=free-spent,sub=[];
        for(let t=i+1;t<pending.length;t++){
          const next=pending[t],m=next.mask|bits[dist[next.j][j]];
          if(fits(m&~Q,room)>=0)sub.push({j:next.j,mask:m});
        }
        if(sub.length<required){pruned++;continue;}
        for(const v of chosen)freq[dist[j][v]]++;
        chosen.push(j);visit(sub,Q,room);chosen.pop();
        for(const v of chosen)freq[dist[j][v]]--;
      }
    }
    visit(initial,0n,extraLimit);
  }
  return {coreCount:data.all.length,branches,pruned,totals};
}
const results={};
for(const n of ['E1','E2','F'])results[n]=paletteCensus(asHighData(quadraticObservers(d[n],6)),6,27,28);
console.log(JSON.stringify(results,null,2));
