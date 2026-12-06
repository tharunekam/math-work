"use strict";

function assert(test,msg){if(!test)throw Error(msg);}
function pop(x){let c=0;while(x){x&=x-1;c++;}return c;}
function parity(x){return pop(x)&1;}
function key(x,i,m){return (x&~(1<<i))*m+i;}
function edges(n,visit){for(let x=0;x<2**n;x++)for(let i=0;i<n;i++)if(!(x&(1<<i)))visit(x,i,x^(1<<i));}

function minimumCut(size,arcs){
  const src=size,sink=size+1,adj=Array.from({length:size+2},()=>[]);
  function add(x,y,c){
    const a={y,c,mate:adj[y].length},b={y:x,c:0,mate:adj[x].length};
    adj[x].push(a);adj[y].push(b);
  }
  for(let x=0;x<size;x++)if(parity(x))add(x,sink,1);else add(src,x,1);
  for(const [x,y,c] of arcs)if(c>0)add(x,y,c);
  let value=0;
  for(;;){
    const level=new Int32Array(size+2).fill(-1),queue=[src];level[src]=0;
    for(let q=0;q<queue.length;q++)for(const e of adj[queue[q]])if(e.c>0&&level[e.y]<0){
      level[e.y]=level[queue[q]]+1;queue.push(e.y);
    }
    if(level[sink]<0)break;
    const next=new Int32Array(size+2);
    function send(x){
      if(x===sink)return true;
      while(next[x]<adj[x].length){
        const e=adj[x][next[x]];
        if(e.c>0&&level[e.y]===level[x]+1&&send(e.y)){
          e.c--;adj[e.y][e.mate].c++;return true;
        }
        next[x]++;
      }
      return false;
    }
    while(send(src))value++;
  }
  return value;
}

function rowData(n,marked,read){
  const m=n-1,N=2**m;
  const insert=(v,i)=>(v%2**i)+Math.floor(v/2**i)*2**(i+1);
  const K=[],Z=[];let vacancies=0,retained=0;
  for(let y=0;y<N;y++)retained+=read(insert(y,marked),marked);
  edges(m,(u,j,v)=>{
    const z=insert(u,marked),axis=j+(j>=marked?1:0);
    const rung=read(z,axis)+read(z^(1<<marked),axis), pair=parity(u)?[v,u]:[u,v];
    if(rung===2){
      assert(!(read(z,marked)&&read(insert(v,marked),marked)),"full marked square");
      K.push(pair);
    }else if(rung===0){
      Z.push(pair);
      vacancies+=+(!read(z,marked)&&!read(insert(v,marked),marked));
    }
  });
  function best(price){
    return N-minimumCut(N,K.map(([x,y])=>[x,y,N+1]).concat(Z.map(([x,y])=>[y,x,price])));
  }
  return {N,K,Z,retained,vacancies,best};
}

function graphStats(n,read){
  const hist=[0,0,0,0,0];let ec=0;
  edges(n,(x,i,y)=>{
    const a=read(x,i);
    assert(a===read(y,i),"physical edge is undirected");
    ec+=a;
    for(let j=i+1;j<n;j++)if(!(x&(1<<j))){
      hist[a+read(x,j)+read(y,j)+read(x^(1<<j),i)]++;
    }
  });
  assert(hist[4]===0,"other directions have a full square");
  return {edges:ec,faces:hist};
}

let cubeGraphs=0,smallRowChecks=0,smallPriceChecks=0;
const smallGaps=[0,0,0];
function explicitSmall(n,mask){
  const ids=Array.from({length:1<<n},()=>[]);let k=0;
  for(let i=0;i<n;i++)for(let x=0;x<1<<n;x++)if(!(x&(1<<i)))ids[x][i]=ids[x^(1<<i)][i]=k++;
  const read=(x,i)=>(mask>>>ids[x][i])&1;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<1<<n;x++)
    if(!(x&((1<<i)|(1<<j)))&&read(x,i)&&read(x,j)&&read(x^(1<<i),j)&&read(x^(1<<j),i))return;
  cubeGraphs++;
  for(let i=0;i<n;i++){
    const r=rowData(n,i,read),prices=[0,1,2,r.N+1],max=prices.map(()=>-Infinity);
    for(let s=0;s<2**r.N;s++){
      if(r.K.some(([a,b])=>((s>>a)&1)&&((s>>b)&1)))continue;
      const z=r.Z.filter(([a,b])=>!((s>>a)&1)&&!((s>>b)&1)).length;
      prices.forEach((p,k)=>{max[k]=Math.max(max[k],pop(s)-p*z);});
    }
    prices.forEach((p,k)=>{assert(r.best(p)===max[k],"all row prices");smallPriceChecks++;});
    smallGaps[Math.min(2,max[0]-max[3])]++;
    if(n<=3)assert(max[0]===max[3],"smallest positive gap dimension");
    smallRowChecks++;
  }
}
for(let z=0;z<4096;z++)explicitSmall(3,z);
let seed=20261206;
for(let a=0;a<2048;a++){seed=(Math.imul(1664525,seed)+1013904223)>>>0;explicitSmall(4,seed);}

function construction(r,h,t){
  const s=r?2**r-2:2,d=s+h+t,m=d+1,n=m+1,N=2**m,L=2**d;
  const word=(1<<h)-1,b=(1<<r)-1,R=1,B=2,C=0;
  const type=new Uint8Array(L),synd=new Uint8Array(L);
  for(let z=0;z<L;z++){
    if(!r){type[z]=(z&3)===0?R:(z&3)===3?B:C;continue;}
    let c=0;
    for(let j=0;j<s;j++)if((z>>j)&1)c^=j+1;
    synd[z]=c;const y=(z>>s)&word;
    if(y===0||(c===0&&pop(y^word)>=2))type[z]=R;
    else if(y===word||(c===b&&pop(y)>=2))type[z]=B;
  }
  const moved=r?(1+(3<<s)):1;assert(type[moved]===C,"moved site starts in third part");type[moved]=R;
  const aN=type.reduce((u,t)=>u+(t===R),0),bN=type.reduce((u,t)=>u+(t===B),0),cN=L-aN-bN;
  let interfaceCount=0;
  edges(d,(x,i,y)=>{if((type[x]===R&&type[y]===B)||(type[x]===B&&type[y]===R))interfaceCount++;});
  assert(interfaceCount===1,"unique marked interface");
  const even=z=>(z<<1)|parity(z),odd=z=>even(z)^1;
  const K=new Set(),tree=new Set();let good=0;
  for(let z=0;z<L;z++){
    if(type[z]!==C){K.add(key(even(z),0,m));continue;}
    let a=-1,b=-1;
    // No guard direction is used as a new double rung.
    for(let j=0;j<s+h;j++){
      if(type[z^(1<<j)]===R)a=j;
      if(type[z^(1<<j)]===B)b=j;
    }
    if(a<0||b<0)continue;
    K.add(key(even(z),a+1,m));K.add(key(odd(z),b+1,m));good++;
  }
  for(const color of [R,B]){
    const first=type.findIndex(t=>t===color),seen=new Set([first]),queue=[first];
    for(let q=0;q<queue.length;q++)for(let k=0;k<d;k++){
      const z=queue[q],next=z^(1<<k);
      if(type[next]!==color||seen.has(next))continue;
      seen.add(next);queue.push(next);
      for(let v=0;v<2;v++)tree.add(key((z<<1)|v,k+1,m));
    }
    assert(seen.size===(color===R?aN:bN),"both address parts connected");
  }
  function read(x,i){
    const slot=x>>1,z=slot>>1;
    if(i===0)return +(parity(slot)?type[z]!==R:type[z]!==B);
    const j=i-1,k=key(slot,j,m);
    if(j<1+s+h)return +K.has(k);
    return tree.has(k)?0:parity(x&~(1<<i));
  }
  const stat=graphStats(n,read),row=rowData(n,0,read),free=row.best(0),covered=row.best(N+1);
  assert(row.retained===free&&free===N/2+cN,"original row maximum");
  assert(row.vacancies===1&&free-covered>=good,"one vacancy has large global row cost");
  for(const price of [0,1,3,Math.max(0,free-covered-1),free-covered,free-covered+1])
    assert(row.best(price)===free-Math.min(price,free-covered),"one-vacancy price profile");
  return {n,read,report:{n,r,h,t,aN,bN,cN,good,free,covered,cost:free-covered,markedVacancy:row.vacancies,...stat}};
}
const examples=[construction(0,0,0),construction(0,0,4),construction(2,4,2),construction(3,4,1)];

function stack(g){
  const {n}=g,m=n-1,N=2**m,t=Math.floor((m-2)/4),old=4*t,nx=2*t;
  assert(t>=1,"paired seed fits");
  function base(y,k){
    let a=0,lin=0;
    for(let u=0;u<t;u++){a+=parity((y>>(2*u))&3);lin^=(y>>(2*u+1))&1;}
    const q=(((a*(a-1)/2)&1)^lin);
    if(k<nx)return (a&1)^parity((y>>(2*(k>>1)))&3)^(k&1);
    if(k<old)return q^parity((y>>nx)&((1<<nx)-1))^((y>>k)&1);
    if(k<old+2)return parity(y&((1<<old)-1))^(k-old);
    return parity(y&~(1<<k));
  }
  const statP=graphStats(m,base);
  function read(x,k){
    const z=x&((1<<n)-1);
    if(k===n)return parity(z);
    if(!(x>>n))return g.read(z,k);
    return k===0?parity(z>>1):base(z>>1,k-1);
  }
  const stat=graphStats(n+1,read),row=rowData(n+1,0,read),free=row.best(0),covered=row.best(2*N+1);
  assert(row.retained===free&&free===g.report.free+N/2&&covered===g.report.covered+N/2,"stack price");
  assert(row.vacancies===1&&stat.faces[0]>0,"positive vacancy stack");
  return {n:n+1,free,covered,cost:free-covered,markedVacancy:row.vacancies,paired:statP,...stat};
}

const result={cubeGraphs,smallRowChecks,smallPriceChecks,smallGaps,examples:examples.map(g=>g.report),
  stacks:examples.filter(g=>g.n>=8).map(stack)};

function saturatedExample(r,h,t,sharp=false,fill=false){
  const s=2**r-2,T=s+h,d=T+1+t,L=2**d,m=d+1,N=2**m,n=m+1,nAll=n+2;
  const route=(1<<h)-1,b=(1<<r)-1,part=new Uint8Array(L),synd=new Uint8Array(L);
  for(let z=0;z<L;z++){
    let c=0;for(let j=0;j<s;j++)if((z>>j)&1)c^=j+1;
    const y=(z>>s)&route;synd[z]=c;
    if(y===0||(c===0&&pop(y^route)>=2))part[z]=1;
    else if(y===route||(c===b&&pop(y)>=2))part[z]=2;
  }
  const z0=1+(3<<s),z1=1+(1<<s),toggle=1<<T;
  assert(!part[z0]&&!part[z1],"new leaves");part[z0]=part[z1]=1;
  const am=z=>z===z0?z1:z===z1?z0:z^toggle;
  const cm=z=>z===(z0^toggle)?z1^toggle:z===(z1^toggle)?z0^toggle:z^toggle;
  const iBit=z=>31-Math.clz32(z);
  const representative=Int32Array.from({length:L},(_,i)=>i),tree=new Set();
  function root(z){while(z!==representative[z]){representative[z]=representative[representative[z]];z=representative[z];}return z;}
  function join(z,w){
    const a=root(z),b=root(w);if(a===b)return false;
    representative[a]=b;tree.add(key(z,iBit(z^w),d));return true;
  }
  const K=new Set(),ev=z=>(z<<1)|parity(z);let good=0,third=0,bridge=-1;
  for(let z=0;z<L;z++)if(part[z]){
    assert(part[am(z)]===part[z]&&am(am(z))===z,"prescribed matching in address parts");
    join(z,am(z));K.add(key(ev(z),0,m));
  }else {
    third++;assert(!part[cm(z)]&&cm(cm(z))===z,"remaining part matching");
    let a=-1,b=-1;for(let j=0;j<s+h;j++){const p=part[z^(1<<j)];if(p===1)a=j;if(p===2)b=j;}
    if(a>=0&&b>=0){K.add(key(ev(z),a+1,m));K.add(key(ev(z)^1,b+1,m));good++;}
  }
  edges(d,(z,k,w)=>{
    if(part[z]&&part[z]===part[w])join(z,w);
    else if(part[z]&&part[w]){assert(bridge<0,"unique interface");bridge=key(z,k,d);}
  });
  assert(bridge>=0&&tree.size===L-third-2,"two spanning trees");
  function independentBuffer(x,i){
    const slice=x>>n,z0=x&((1<<n)-1),u=z0>>1,z=u>>1,odd=parity(u);
    if(i>=n)return (z0&1)^(i-n);
    if(!i)return !slice?+(odd?part[z]!==1:part[z]!==2):odd;
    const j=i-1,passive=j>T+1,k=key(u,j,m),w=j?z^(1<<(j-1)):z;
    const ak=j?key(z,j-1,d):-1,across=parity(z0&~(1<<i));
    if(!slice)return passive?(tree.has(ak)?0:across):+K.has(k);
    if(slice===1||slice===2){
      if(part[z]||part[w])return +(tree.has(ak)||ak===bridge);
      return j===0?1:passive?across^1:0;
    }
    if(part[z]||part[w])return +(j===0);
    return +(w===cm(z)||(passive&&across));
  }
  const bt=bridge%d,bRoot=Math.floor(bridge/d),bTip=bRoot^(1<<bt);
  const aEnd=part[bRoot]===1?bRoot:bTip,bEnd=aEnd^bRoot^bTip;
  const aTip=ev(aEnd)^1,bTap=ev(bEnd),critBit=aTip&1;
  assert((bTap&1)===critBit,"distinguished interface endpoints");
  const guardCuts=new Set();
  for(const e of tree){
    const k=e%d,z=Math.floor(e/d),w=z^(1<<k);
    if(k<=T)continue;
    for(let j=0;j<d;j++)if(!part[z^(1<<j)]&&!part[w^(1<<j)])guardCuts.add(key(z^(1<<j),k,d));
  }
  let regular=0;
  for(let z=0;z<L;z++)if(!part[z]){
    let aa=-1,bb=-1;for(let k=0;k<s+h;k++){
      if(part[z^(1<<k)]===1)aa=z^(1<<k);if(part[z^(1<<k)]===2)bb=z^(1<<k);
    }
    if(aa>=0&&bb>=0&&aa!==aEnd&&bb!==bEnd)regular++;
  }
  function joinedBuffer(x,i){
    const slice=x>>n,x0=x&((1<<n)-1),u=x0>>1,z=u>>1,odd=parity(u)^parity(slice);
    if(i>=n){
      const k=i-n;
      if(!part[z]||(!k&&(slice&2)))return 0;
      if((u===aTip||u===bTap)&&(slice&~(1<<k))===0)return +((x0&1)===k);
      return 1;
    }
    if(!i)return +(odd?part[z]!==1:part[z]!==2);
    const j=i-1,passive=j>T+1,w=j?z^(1<<(j-1)):z,ak=j?key(z,j-1,d):-1;
    const mid=slice===1||slice===2,across=parity(x0&~(1<<i));
    if(passive&&!part[z]&&!part[w])return +(across&&!(mid&&guardCuts.has(ak)));
    if(mid){
      if(tree.has(ak))return 1;
      if(ak===bridge)return +((x0&1)===slice-1);
      return +!!(j&&K.has(key(u^1,j,m)));
    }
    if(slice===3&&ak===bridge&&(u&1)===critBit)return x0&1;
    return +K.has(key(u,j,m));
  }
  const read=sharp?joinedBuffer:independentBuffer;
  const certified=sharp?4*regular:good;
  function saturate(dim,read,reverse=false){
    const size=1<<dim,field=new Uint32Array(size);
    edges(dim,(x,i,y)=>{if(read(x,i)){field[x]|=1<<i;field[y]|=1<<i;}});
    function detour(x,i){
      const e=1<<i,y=x^e;
      let both=field[x]&field[y];while(both){const b=both&-both;both^=b;if(field[x^b]&e)return true;}return false;
    }
    let added=0,locked=0;
    for(let u=0;u<size;u++){const x=reverse?size-u-1:u;
      for(let k=0;k<dim;k++){const i=reverse?dim-k-1:k,e=1<<i;
        if(!(x&e)&&!(field[x]&e)&&!detour(x,i)){field[x]|=e;field[x^e]|=e;added++;}
      }}
    const get=(x,i)=>(field[x]>>i)&1;
    edges(dim,(x,i)=>{if(!get(x,i)){assert(detour(x,i),"saturation certificate");locked++;}});
    return {get,added,locked};
  }
  if(fill){
    const j=bt+2,edge=1<<j,num=1<<nAll,mask=(1<<nAll)-1;
    const extra=new Uint8Array(num);
    const fillRead=(x,k)=>k===j && extra[x&~edge]?1:read(x,k);
    let filled=0;
    edges(nAll,(x,k,y)=>{
      if(k!==j||(x&1)||part[(x&((1<<n)-1))>>2]||part[(y&((1<<n)-1))>>2]||read(x,j))return;
      for(let q=0;q<nAll;q++)if(q!==j&&fillRead(x,q)&&fillRead(y,q)&&fillRead(x^(1<<q),j))return;
      extra[x]=1;filled++;
    });
    const whole=saturate(nAll,fillRead);
    const hr=rowData(nAll,0,whole.get),jr=rowData(nAll,j,whole.get);
    const swap=x=>((x&1)===((x>>j)&1))?x:x^(edge|1);
    function folded(x,k){
      const u=x&mask;
      if(k===nAll)return parity(u);
      return !(x>>nAll)?whole.get(u,k):whole.get(swap(u),k===0?j:k===j?0:k);
    }
    const done=saturate(nAll+1,folded,true),stats=graphStats(nAll+1,done.get);
    function choices(k,partner){
      const d0=rowData(nAll+1,k,done.get),N0=d0.N,paxis=partner-(partner>k);
      const insert=u=>u%2**k+Math.floor(u/2**k)*2**(k+1);
      let target=0;const zz=d0.Z.filter(([u,v])=>{
        const was=done.get(insert(u),k)||done.get(insert(v),k);
        if((u^v)===(1<<paxis)&&!was)target++;
        return was||(u^v)===(1<<paxis);
      });
      const covered=N0-minimumCut(N0,d0.K.map(([u,v])=>[u,v,N0+1]).concat(zz.map(([u,v])=>[v,u,N0+1])));
      assert(target===2&&covered>=N0/2,"two specified empty squares, parity feasible");
      return {rowSize:d0.retained,free:d0.best(0),withTargets:covered,loss:d0.retained-covered,target};
    }
    const c0=choices(0,j),c1=choices(j,0);
    assert(hr.vacancies===1&&hr.best(0)===hr.retained,"filling leaves marked optimum");
    const hardLoss=hr.retained-hr.best(hr.N+1);
    for(const c of [c0,c1])assert(c.loss>=hardLoss-(3*hr.N/2-hr.retained-jr.retained),"compensation bound in other slice");
    return {n:nAll+1,partner:j,filled,hard:hr.retained,medium:jr.retained,hardLoss,sourceLocked:whole.locked,
      foldedLocked:done.locked,after:stats,first:c0,second:c1};
  }
  const initial=graphStats(nAll,read),first=rowData(nAll,0,read);
  assert(first.vacancies===1&&first.best(0)===first.retained,"one original vacancy and maximum");
  const sat=saturate(nAll,read),after=graphStats(nAll,sat.get),second=rowData(nAll,0,sat.get);
  const free=second.best(0),covered=second.best(second.N+1);
  assert(free===first.retained&&second.retained===free&&second.vacancies===1&&free-covered>=certified,"saturated one-row obstruction");
  const report={n:nAll,originalMarkedSlots:N,good,...(sharp?{regular}:{}),free,covered,cost:free-covered,added:sat.added,
    locked:sat.locked,initial,after};
  const pDim=nAll-1,extra=pDim&1,old=pDim-extra,a=Math.max(4,Math.floor(old/4)),nx=2*a,ny=old-nx;
  const yMask=((1<<ny)-1)<<nx;
  assert(ny>=2,"guarded seed has room");
  function paired(y,k){
    const yp=parity(y&yMask);
    if(k<6){const h=(1+(k>>1))%3;return yp^parity((y>>(2*h))&3)^(k&1);}
    let count=0,lin=0;for(let h=0;h<a;h++){count+=parity((y>>(2*h))&3);lin^=(y>>(2*h+1))&1;}
    if(k<nx)return (count&1)^parity((y>>(2*(k>>1)))&3)^(k&1);
    if(k<old)return (((count*(count-1)/2)&1)^lin)^yp^((y>>k)&1);
    return parity(y&((1<<old)-1));
  }
  function stacked(x,i){
    const u=x&((1<<nAll)-1);
    if(i===nAll)return parity(u);
    if(!(x>>nAll))return sat.get(u,i);
    return i===0?parity(u>>1):paired(u>>1,i-1);
  }
  const whole=saturate(nAll+1,stacked,true),st=graphStats(nAll+1,whole.get),row=rowData(nAll+1,0,whole.get);
  const M=row.best(0),C=row.best(row.N+1);
  assert(row.retained===M&&row.vacancies===1&&M-C>=certified&&st.faces[0]>0,"saturated positive vacancy");
  return {one:report,stack:{n:nAll+1,good,...(sharp?{regular}:{}),free:M,covered:C,cost:M-C,added:whole.added,locked:whole.locked,...st}};
}

result.saturated=[[2,4,0],[2,4,2],[3,4,0]].map(a=>saturatedExample(...a));
result.saturatedSharp=[[2,4,0],[2,4,2],[3,4,0]].map(a=>saturatedExample(...a,true));
result.twoTargets=[[2,4,0],[2,4,2],[3,4,0]].map(a=>saturatedExample(...a,true,true));
console.log(JSON.stringify(result,null,2));
