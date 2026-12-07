import {readFileSync} from 'node:fs';
const templates=JSON.parse(readFileSync(new URL('../finite-sixteen-catalogue/lattice-shapes.json',import.meta.url),'utf8'));
function reflectionAudit(base) {
 const q=(x,y)=>x*x+x*y+y*y, gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const line=(z,v)=>{let A=2*(v[0]-z[0])+v[1]-z[1],B=2*(v[1]-z[1])+v[0]-z[0],C=q(...v)-q(...z);const g=[A,B,C].reduce(gcd,0)*((A||B)<0?-1:1);return [A/g,B/g,C/g].join(',');};
 const spectrum={}, maximal={}, axes=[], cores=[];
 for(let mask=0;mask<2**base.length;mask++){
  let set=base.filter((_,i)=>mask&(1<<i));if(set.length!==14)continue;
  const pal=new Set(), lines=new Map();
  for(let i=0;i<14;i++)for(let j=0;j<i;j++){
   const x=set[i],y=set[j],l=line(x,y);pal.add(q(x[0]-y[0],x[1]-y[1]));
   lines.set(l,(lines.get(l)||0)+1);
  }
  if(pal.size!==7)continue;
  const best=Math.max(...lines.values()), full=[...lines].filter(z=>z[1]===7).map(z=>z[0]);
  spectrum[full.length]=(spectrum[full.length]||0)+1;
  maximal[best]=(maximal[best]||0)+1;
  if(full.length)axes.push({mask,lines:full});cores.push({mask,set,lines:[...lines]});
 }
 return {spectrum,maximal,axes,cores};
}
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
  // For seven new lengths, all seven pair bisectors cannot coincide
  // in any of the classified fourteen-site triangular-grid cores.
  const lineMap=new Map();
  for(let i=0;i<base.length;i++)for(let j=0;j<i;j++){
    const [x,y]=base[i],[a,b]=base[j];
    let A=2*(a-x)+b-y,B=2*(b-y)+a-x,C=q(a,b)-q(x,y);
    const h=[A,B,C].reduce(gcd,0)*((A||B)<0?-1:1);A/=h;B/=h;C/=h;
    const k=[A,B,C].join(',');if(!lineMap.has(k))lineMap.set(k,{A,B,C,count:0});lineMap.get(k).count++;
  }
  const lineRows=[...lineMap.values()];
  for(let i=0;i<lineRows.length;i++){
    const {A,B,C,count}=lineRows[i];
    for(let j=0;j<i;j++){
      const {A:a,B:b,C:c}=lineRows[j],den=A*b-B*a;if(!den)continue;
      put(normalized(0,C*b-B*c,0,A*c-C*a,0,den));
    }
    if(count<6)continue;
    const H=A*A-A*B+B*B,den=2*H;
    for(const [a,b] of base)for(const f of old){
      const delta=C-A*a-B*b,R=4*H*f-3*delta*delta;if(R<0)continue;
      const [s,k]=squarefree(R);
      for(const sign of [-1,1]){
        const X=a*den+delta*(2*A-B),Y=b*den+delta*(2*B-A),U=sign*k*B,V=-sign*k*A;
        put(s<=1?normalized(0,X+U,0,Y+V,0,den):normalized(s,X,U,Y,V,den));
      }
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
function generalMetric() {
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const mulRoot=(r,s)=>{const g=gcd(r,s);return [r/g*(s/g),g];};
  return function squared(p,q){
    const [s,a,b,c,d,e]=p,[t,A,B,C,D,E]=q;
    const vx=[[1,a*E-A*e],[s,b*E],[t,-B*e]].filter(v=>v[1]);
    const vy=[[1,c*E-C*e],[s,d*E],[t,-D*e]].filter(v=>v[1]);
    const terms=new Map();
    for(const [u,v] of [[vx,vx],[vx,vy],[vy,vy]])for(const [i,x] of u)for(const [j,y] of v){
      if(!i||!j)throw Error('malformed rational point');
      const [r,g]=mulRoot(i,j),w=(terms.get(r)||0)+g*x*y;
      if(!Number.isSafeInteger(w))throw Error('unsafe product');terms.set(r,w);
    }
    const used=[...terms].filter(([,c])=>c).sort(([i],[j])=>i-j),den=(e*E)**2,g=used.reduce((z,item)=>gcd(z,item[1]),den);
    return used.map(([r,c])=>r+'='+c/g).join(';')+'/'+den/g;
  }
}
function indexCore(core,options) {
  const dist=generalMetric(),pal=[1,3,4,7,9,12,13],ids=new Map(pal.map((n,i)=>['1='+n+'/1',i]));
  const sites=core.map(([a,b])=>[0,a,0,b,0,1]).concat(options);
  const key=d=>ids.has(d)?ids.get(d):(ids.set(d,ids.size),ids.size-1);
  const table=sites.map((x,i)=>sites.slice(0,i).map(y=>key(dist(x,y))));
  const bits=Array.from({length:ids.size},(_,i)=>i<7?0n:1n<<BigInt(i-7));
  const spoke=options.map((_,i)=>table[i+14].slice(0,14).reduce((m,d)=>m|bits[d],0n));
  return {table,bits,spoke};
}
function paletteFamilies(spoke,k,need) {
  const masks=[...new Set(spoke)],weights=new Map();
  for(const m of spoke)weights.set(m,1+(weights.get(m)||0));
  function card(m){let c=0;for(;m;m&=m-1n){if(++c>k)return k+1;}return c;}
  const seen=new Set([0n]),queue=[0n],keep=[];
  for(let head=0;head<queue.length;head++){
    const p=queue[head],kids=new Set();let contain=0,compatible=0;
    for(const m of masks){
      const q=p|m,w=weights.get(m);
      if(q===p){contain+=w;compatible+=w;}
      else if(card(q)<=k){compatible+=w;kids.add(q);}
    }
    if(compatible<need)continue;
    if(contain>=need)keep.push([p,contain,card(p)]);
    for(const q of kids)if(!seen.has(q)){seen.add(q);queue.push(q);}
  }
  return {seen:seen.size,keep};
}
function finalFamilies(table,bits,spoke,p,n,limit,visit) {
  const h=14,need=n-h,opts=spoke.flatMap((m,i)=>(m&~p)===0n?[i+h]:[]);
  const sites=Array.from({length:h},(_,i)=>i).concat(opts);
  const freq=new Int32Array(bits.length),within=new Set();
  const has=(d)=>d<7||(bits[d]&p)!==0n;
  for(let j=1;j<sites.length;j++)for(let i=0;i<j;i++){const d=table[sites[j]][sites[i]];freq[d]++;if(!has(d))within.add(d);}
  let oldRare=0;for(let d=0;d<bits.length;d++)if(has(d)&&freq[d]<=n)oldRare++;
  if(oldRare>1)return;
  const high=[...within].filter(d=>freq[d]>n),low=[...within].filter(d=>freq[d]<=n);
  let left=limit;for(let m=p;m;m&=m-1n)left--;
  const possible=(i,q,r)=>{
    visit(q,opts,oldRare,high.length,low.length);
    if(!r)return;
    if(!oldRare)for(const d of low)visit(q|bits[d],opts,oldRare,high.length,low.length);
    for(let j=i;j<high.length;j++)possible(j+1,q|bits[high[j]],r-1);
  };
  possible(0,p,left);
}
function pruneClique(table,bits,p,opts,n,stats) {
  const required=bits.map((bit,i)=>i<7||(bit&p)!==0n?i:-1).filter(i=>i>=0);
  const map=new Int16Array(bits.length);map.fill(-1);required.forEach((d,i)=>map[d]=i);
  const h=14,selected=Array.from({length:h},(_,i)=>i),freq=new Int16Array(required.length);
  const get=(a,b)=>map[table[Math.max(a,b)][Math.min(a,b)]];
  for(let j=1;j<h;j++)for(let i=0;i<j;i++)freq[get(j,i)]++;
  const total=n*(n-1)/2;
  function visit(pending) {
    stats.nodes++;
    const need=n-selected.length;
    if(pending.length<need)return;
    let spent=0,discount=0;
    for(const f of freq){spent+=Math.max(f,n+1);discount=Math.max(discount,n+1-Math.max(1,f));}
    if(spent-discount>total){stats.mass++;return;}
    if(!need){if(freq.some(f=>!f))return;
      if(freq.filter(f=>f<=n).length<=1)throw Error('candidate '+JSON.stringify(selected));return;}
    // Repeatedly delete vertices that cannot belong to a clique of the required size.
    while(true){
      const filtered=pending.filter(v=>{let deg=0;for(const w of pending)if(v!==w&&get(v,w)>=0)deg++;return deg>=need-1;});
      if(filtered.length===pending.length)break;
      pending=filtered;if(pending.length<need){stats.degree++;return;}
    }
    const scores=required.map(()=>[]);let rare=0;
    for(const v of pending){
      const prior=new Int16Array(required.length),next=new Int16Array(required.length);
      for(const w of selected){const z=get(v,w);if(z<0)throw Error('incompatible prefilter');prior[z]++;}
      for(const w of pending)if(v!==w){const z=get(v,w);if(z>=0)next[z]++;}
      for(let j=0;j<prior.length;j++)scores[j].push(2*prior[j]+Math.min(need-1,next[j]));
    }
    for(let j=0;j<scores.length;j++){
      scores[j].sort((a,b)=>b-a);let upper=2*freq[j];for(let i=0;i<need;i++)upper+=scores[j][i];
      if(upper<2 || (upper<2*(n+1)&&++rare>=2)){stats.frequency++;return;}
    }
    for(let i=0;i+need<=pending.length;i++){
      const v=pending[i],compatible=pending.slice(i+1).filter(w=>get(v,w)>=0);
      if(compatible.length+1<need)continue;
      for(const w of selected)freq[get(v,w)]++;
      selected.push(v);visit(compatible);selected.pop();
      for(const w of selected)freq[get(v,w)]--;
    }
  }
  visit(opts);
}
function checkCore(core,options,n){
 const {table,bits,spoke}=indexCore(core,options);
 const families=paletteFamilies(spoke,7,n-14);const stats={spoke:families.keep.length,masks:0,nodes:0,degree:0,frequency:0,mass:0};
 for(const [p] of families.keep)finalFamilies(table,bits,spoke,p,n,7,(q,opts)=>{
   stats.masks++;pruneClique(table,bits,q,opts,n,stats);
 });
 return stats;
}
function peakFamilies(table,bits,spoke,p,n,limit,visit) {
  const h=14,need=n-h,opts=spoke.flatMap((m,i)=>(m&~p)===0n?[i+h]:[]);
  const sites=Array.from({length:h},(_,i)=>i).concat(opts);
  const freq=new Int32Array(bits.length),within=new Set();
  const has=(d)=>d<7||(bits[d]&p)!==0n;
  for(let j=1;j<sites.length;j++)for(let i=0;i<j;i++){const d=table[sites[j]][sites[i]];freq[d]++;if(!has(d))within.add(d);}
  let oldRare=0;for(let d=0;d<bits.length;d++)if(has(d)&&freq[d]<=16)oldRare++;
  if(oldRare>1)return;
  const high=[...within].filter(d=>freq[d]>16),low=[...within].filter(d=>freq[d]<=16);
  let left=limit;for(let m=p;m;m&=m-1n)left--;
  const possible=(i,q,r)=>{
    if(!r)visit(q,opts,oldRare,high.length,low.length);
    if(!r)return;
    if(!oldRare&&r===1)for(const d of low)visit(q|bits[d],opts,oldRare,high.length,low.length);
    for(let j=i;j<high.length;j++)possible(j+1,q|bits[high[j]],r-1);
  };
  possible(0,p,left);
}
function prunePeak(table,bits,p,opts,n,stats) {
  const required=bits.map((bit,i)=>i<7||(bit&p)!==0n?i:-1).filter(i=>i>=0);
  const map=new Int16Array(bits.length);map.fill(-1);required.forEach((d,i)=>map[d]=i);
  const h=14,selected=Array.from({length:h},(_,i)=>i),freq=new Int16Array(required.length);
  const get=(a,b)=>map[table[Math.max(a,b)][Math.min(a,b)]];
  for(let j=1;j<h;j++)for(let i=0;i<j;i++)freq[get(j,i)]++;
  const total=n*(n-1)/2;
  function visit(pending) {
    stats.nodes++;
    const need=n-selected.length;
    if(pending.length<need)return;
    if(freq.some(f=>f>31)){stats.mass++;return;}
    let spent=0,discount=0;
    for(const f of freq){spent+=Math.max(f,n+1);discount=Math.max(discount,n+1-Math.max(1,f));}
    
    if(!need){if(freq.some(f=>!f))return;
      if(freq.every(f=>f<=31))throw Error('candidate '+JSON.stringify(selected));return;}
    // Repeatedly delete vertices that cannot belong to a clique of the required size.
    while(true){
      const filtered=pending.filter(v=>{let deg=0;for(const w of pending)if(v!==w&&get(v,w)>=0)deg++;return deg>=need-1;});
      if(filtered.length===pending.length)break;
      pending=filtered;if(pending.length<need){stats.degree++;return;}
    }
    const scores=required.map(()=>[]);let capacity=0;
    for(const v of pending){
      const prior=new Int16Array(required.length),next=new Int16Array(required.length);
      for(const w of selected){const z=get(v,w);if(z<0)throw Error('incompatible prefilter');prior[z]++;}
      for(const w of pending)if(v!==w){const z=get(v,w);if(z>=0)next[z]++;}
      for(let j=0;j<prior.length;j++)scores[j].push(2*prior[j]+Math.min(need-1,next[j]));
    }
    for(let j=0;j<scores.length;j++){
      scores[j].sort((a,b)=>b-a);let upper=2*freq[j];for(let i=0;i<need;i++)upper+=scores[j][i];
      capacity+=Math.min(31,Math.floor(upper/2));
    }
    if(capacity<total){stats.frequency++;return;}
    for(let i=0;i+need<=pending.length;i++){
      const v=pending[i],compatible=pending.slice(i+1).filter(w=>get(v,w)>=0);
      if(compatible.length+1<need)continue;
      for(const w of selected)freq[get(v,w)]++;
      selected.push(v);visit(compatible);selected.pop();
      for(const w of selected)freq[get(v,w)]--;
    }
  }
  visit(opts);
}
function checkPeak(core,options,n){
 const {table,bits,spoke}=indexCore(core,options);
 const families=paletteFamilies(spoke,7,n-14);const stats={spoke:families.keep.length,masks:0,nodes:0,degree:0,frequency:0,mass:0};
 for(const [p] of families.keep)peakFamilies(table,bits,spoke,p,n,7,(q,opts)=>{
   stats.masks++;prunePeak(table,bits,q,opts,n,stats);
 });
 return stats;
}

function addCounts(s,c){for(const [k,v] of Object.entries(c))s[k]=(s[k]||0)+v;}
const answer={};
for(const type of ['E1','E2','F']){
 const template=templates[type],axes=reflectionAudit(template);
 if(axes.axes.length)throw Error('fixed-point-free symmetry requires a separate case');
 const data=quadraticObservers(template,7);
 const counts={29:{},30:{},peak31:{}};
 for(const {core,options} of data.cores){
   addCounts(counts[29],checkCore(core,options,29));
   addCounts(counts[30],checkCore(core,options,30));
   addCounts(counts.peak31,checkPeak(core,options,29));
 }
 answer[type]={cores:data.cores.length,maximum_reflection_pair_histogram:axes.maximal,raw:data.raw,retained:data.surviving,counts};
}
console.log(JSON.stringify(answer,null,2));
