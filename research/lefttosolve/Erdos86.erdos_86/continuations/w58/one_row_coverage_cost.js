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
console.log(JSON.stringify(result,null,2));
