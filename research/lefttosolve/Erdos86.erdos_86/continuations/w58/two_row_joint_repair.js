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


function jointExample(r,h,t,shield=false){
  const count=2**r-1,aux=count+h,d=aux+4+t,m=d+1,slots=2**m,physical=2+m+4;
  const N=2**physical,wide=slots-1,route=(1<<h)-1;
  const U=new Uint8Array(1<<d),axis=new Int16Array(1<<d).fill(-1);
  const gate=(x,k)=>(x>>k)&1;
  for(let z=0;z<1<<d;z++){
    let c=0;for(let j=0;j<count;j++)if(gate(z,j))c^=j+1;
    U[z]=+(!c||!((z>>count)&route));if(!U[z])axis[z]=c-1;
  }
  const occupied=U.reduce((a,b)=>a+b,0),outside=(1<<d)-occupied;
  const ev=z=>(z<<1)|parity(z),core=new Set();
  for(let z=0;z<1<<d;z++){
    if(U[z])core.add(key(ev(z),0,m));
    else core.add(key(ev(z),1+axis[z],m));
  }

  const tree=new Set(),parent=Int32Array.from({length:1<<d},(_,i)=>i);
  function find(x){while(parent[x]!==x){parent[x]=parent[parent[x]];x=parent[x];}return x;}
  function join(x,y){
    const a=find(x),b=find(y);if(a===b)return;
    parent[a]=b;tree.add(key(x,31-Math.clz32(x^y),d));
  }
  for(let z=0;z<1<<d;z++)if(U[z])join(z,z^(1<<aux));
  edges(d,(z,k,w)=>{if(U[z]&&U[w])join(z,w);});
  assert(tree.size===occupied-1,'connected protected core and matching');
  const buffer=Array.from({length:4},(_,s)=>(1<<s)|(1<<((s+1)%4)));
  function hardRow(v){return +(!U[v>>1]||!parity(v));}
  function armId(s){return s&&!(s&(s-1))?31-Math.clz32(s):-1;}
  function marker(c,k){return 2*k+gate(c,1-k);}
  function frozen(v,j,c,arm,all){
    const z=v>>1,passive=j>=1+aux+4;
    if(arm<0)return j===0?1:passive?parity(all&~(1<<(j+2))):0;
    const hardAxis=arm>>1,base=gate(c,hardAxis)+2*(gate(c,1-hardAxis)^(arm&1));
    if(base<2&&core.has(key(v,j,m)))return 1;
    if(U[z])return +(j===0);
    const w=j?z^(1<<(j-1)):z;if(U[w])return 0;
    if(passive)return parity(all&~(1<<(j+2)));
    if(j===1+aux+(base&1))return 1;
    if(base>=2&&j===1+aux+2+(gate(z,aux)^gate(z,aux+1)))return 1;
    return 0;
  }
  function read(x,k){
    const c=x&3,v=(x>>2)&wide,sel=x>>(m+2),arm=armId(sel),buf=shield?buffer.indexOf(sel):-1;
    if(k<2){
      if(sel===0&&v===0)return 0;
      if(buf>=0)return parity(v)^+(k!==(buf>>1));
      if(arm<0)return parity(v)^k;
      if(marker(c,k)===arm)return hardRow(v);
      return parity(v)^+(k===(arm>>1));
    }
    if(k<2+m){
      if(buf>=0){const j=k-2,z=v>>1,w=j?z^(1<<(j-1)):z;
        if(U[z]||U[w])return +(j>0&&tree.has(key(z,j-1,d)));
      }
      return frozen(v,k-2,c,arm,x);
    }
    const a=k-m-2;
    if(shield&&U[v>>1]&&buffer.some((w,s)=>(sel&~(1<<a))===(1<<s)&&(w^sel)===(1<<a)))return 1;
    if(shield&&U[v>>1]&&buf>=0&&((sel^(1<<a))===(1<<buf)))return 1;
    return +(v===0&&(sel&~(1<<a))===0&&marker(c,a>>1)===a);
  }
  const stats=graphStats(physical,read),out=[];
  for(let arm=0;arm<4;arm++)for(let q=0;q<4;q++){
    const k=q>>1,side=q&1,selector=1<<arm;
    function local(y,j){
      const u=y&1,v=y>>1,c=(u<<k)|(side<<(1-k)),x=c+(v<<2)+(selector<<(m+2));
      return read(x,j===0?k:j+1);
    }
    const row=rowData(m+1,0,local),free=row.best(0);
    const arcs=row.K.map(([e,o])=>[e,o,slots+1]).concat(row.Z.map(([e,o])=>[o,e,slots+1]));
    const forced=slots-minimumCut(slots,arcs.concat([[0,slots+1,slots+1]]));
    assert(row.retained===free&&row.vacancies===0,"original arm is maximum and internally covered");
    if(q===arm)assert(free-forced===outside,"exact hard cost when its even port is forbidden");
    else assert(free===slots/2,"weak perfect double-rung matching");
    out.push({arm,q,free,forced:q===arm?forced:null});
  }
  let vacancies=0,ports=0;const counts=[0,0];
  for(let x=0;x<N;x+=4){
    const values=[read(x,0),read(x+2,0),read(x,1),read(x+1,1)];
    if(!values.some(v=>v))vacancies++;
    counts[0]+=values[0]+values[1];counts[1]+=values[2]+values[3];
  }
  for(let a=0;a<4;a++){
    const k=a>>1,side=(a&1)<<(1-k),sw=m+2+a;
    assert(!read(side,k)&&read(side,sw)&&read(side^(1<<k),sw)&&read(side^(1<<sw),k),
      "target addition forces the arm port off");ports++;
  }
  assert(vacancies===1,"only one ij target in whole cube");
  const report={dimension:physical,oneRowSlots:N/2,oneArmFieldSlots:slots,r,h,t,coreAddresses:occupied,
    outside,ports,targetPairVacancies:vacancies,minimumJointLossLowerBound:outside-2,markedCounts:counts,
    source:stats,armBudgets:out};
  if(!shield)return report;

  function saturate(n,get){
    const field=new Uint32Array(1<<n);
    edges(n,(x,i,y)=>{if(get(x,i)){field[x]|=1<<i;field[y]|=1<<i;}});
    const val=(x,i)=>(field[x]>>i)&1;
    function locked(x,i){
      const e=1<<i;let both=field[x]&field[x^e];
      while(both){const w=both&-both;both^=w;if(field[x^w]&e)return true;}return false;
    }
    let added=0,omitted=0;
    edges(n,(x,i,y)=>{if(!val(x,i)&&!locked(x,i)){field[x]|=1<<i;field[y]|=1<<i;added++;}});
    edges(n,(x,i)=>{if(!val(x,i)){assert(locked(x,i),'every physical omission is saturated');omitted++;}});
    return {val,added,omitted};
  }
  const sat=saturate(physical,read),final=graphStats(physical,sat.val);
  let target=0,extra=0,held=0;
  for(let x=0;x<N;x+=4)if(!(sat.val(x,0)||sat.val(x+2,0)||sat.val(x,1)||sat.val(x+1,1)))target++;
  assert(target===1,'saturated sole target');
  for(let arm=0;arm<4;arm++){
    const k=arm>>1,side=(arm&1)<<(1-k);
    for(const a of tree){
      const z=Math.floor(a/d),j=a%d;
      for(let v=0;v<2;v++)for(let w=0;w<2;w++){
        const c=side|(w<<k),x=((1<<arm)<<(m+2))|((2*z+v)<<2)|c;
        assert(!sat.val(x,3+j),'tree locks survive completion');held++;
      }
    }
    function loc(y,j){
      const u=y&1,v=y>>1,c=side|(u<<k),x=c+(v<<2)+((1<<arm)<<(m+2));
      return sat.val(x,j===0?k:j+1);
    }
    const corr=rowData(m+1,0,loc);
    const arcs=corr.K.map(([e,o])=>[e,o,slots+1]).concat(corr.Z.map(([e,o])=>[o,e,slots+1]));
    assert(corr.retained===corr.best(0)&&corr.vacancies===0,'saturated hard arm maximum');
    const forced=slots-minimumCut(slots,arcs.concat([[0,slots+1,slots+1]]));
    assert(corr.retained-forced>=outside,'protected lower after saturation');
  }
  edges(physical,(x,k)=>{if(k<2)extra+=sat.val(x,k)-read(x,k);});assert(extra<=2,'global compensation bound');
  report.saturation={added:sat.added,omitted:sat.omitted,markedAdded:extra,held,target,final};
  if(physical<=15){
    const q=physical-2,old=q-(q%2),nx=2*Math.max(4,Math.floor(old/4)),ymask=(2**old-1)^(2**nx-1);
    assert(old-nx>=2,'paired seed dimensions');
    function upper(x,k){
      if(k<2)return parity((x&(N-1))&~(1<<k));
      const z=(x&(N-1))>>2,axis=k-2,yp=parity(z&ymask);
      let count=0,lin=0;
      for(let j=0;j<nx/2;j++){count+=parity((z>>(2*j))&3);lin^=gate(z,2*j+1);}
      if(axis<6)return yp^parity((z>>(2*((1+(axis>>1))%3)))&3)^(axis&1);
      if(axis<nx)return (count&1)^parity((z>>(2*(axis>>1)))&3)^(axis&1);
      if(axis<old)return (((count*(count-1)/2)&1)^lin^yp^gate(z,axis));
      return parity(z&(2**old-1));
    }
    function stack(x,k){
      if(k===physical)return parity(x&(N-1));
      return (x&N)?upper(x,k):sat.val(x,k);
    }
    const made=saturate(physical+1,stack),stat=graphStats(physical+1,made.val);
    let targets=0,innerGains=0,guardMatching=0;
    for(let x=0;x<2*N;x+=4){
      const bits=[made.val(x,0),made.val(x+2,0),made.val(x,1),made.val(x+1,1)];
      if(!bits.some(Boolean))targets++;
    }
    edges(physical+1,(x,k)=>{if(k!==physical)innerGains+=made.val(x,k)-stack(x,k);});
    for(let x=N;x<2*N;x+=4){
      const a=made.val(x,2)?2:3;
      for(let c=0;c<4;c++)assert(made.val(x+c,a),'upper common guard matching');
      guardMatching++;
    }
    assert(targets===1&&innerGains===0&&stat.faces[0]>0,'saturated mixed joint price');
    report.positiveVacancyStack={dimension:physical+1,guardMatching,targets,innerGains,
      selectorGains:made.added,vacancies:stat.faces[0],histogram:stat.faces,
      minimumJointLossLowerBound:outside-2,oneRowSlots:N};
  }
  return report;

}


function exactTwo(){
  const n=3,N=1<<n,slots=N/2,size=2*slots,idx=Array.from({length:N},()=>[]);
  let serial=0;for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))idx[x][i]=idx[x^(1<<i)][i]=serial++;
  let graphs=0,comparisons=0,cuts=0,enumerated=0;
  for(let mask=0;mask<4096;mask++){
    const read=(x,i)=>(mask>>idx[x][i])&1;
    let valid=true;
    for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(x&((1<<i)|(1<<j)))&&
      read(x,i)&&read(x,j)&&read(x^(1<<i),j)&&read(x^(1<<j),i))valid=false;
    if(!valid)continue;graphs++;
    for(let p=0;p<n;p++)for(let q=p+1;q<n;q++){
      const face=[],arc=[],hard=[],cover=[];
      const id=(x,k)=>{
        const v=(x%2**k)+((x>>(k+1))<<k);
        return k===p?v:slots+(v^1);
      };
      for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(x&((1<<i)|(1<<j)))){
        if(i===p&&j===q){face.push([id(x,p),id(x,q),id(x^(1<<q),p),id(x^(1<<p),q)]);continue;}
        const k=i===p||i===q?i:j,b=i+j-k,u=id(x,k),v=id(x^(1<<b),k);
        const e=parity(u)?v:u,o=e===u?v:u,d=read(x,b)+read(x^(1<<k),b);
        if(d===2){arc.push([e,o,size+1]);hard.push([e,o]);}
        if(!d&&(read(x,k)||read(x^(1<<b),k))){arc.push([o,e,size+1]);cover.push([e,o]);}
      }
      let direct=-1,byCuts=-1;
      for(let s=0;s<1<<size;s++){
        enumerated++;const b=k=>(s>>k)&1;
        if(hard.some(([u,v])=>b(u)&&b(v))||cover.some(([u,v])=>!b(u)&&!b(v)))continue;
        if(face.some(v=>v.every(k=>!b(k))||v.every(k=>b(k))))continue;
        direct=Math.max(direct,pop(s));
      }
      for(let a=0;a<16;a++){
        const xy=arc.slice();
        face.forEach((f,k)=>{const t=(a>>(2*k))&3,u=f[t&1],v=f[2+(t>>1)];xy.push([u,v,size+1],[v,u,size+1]);});
        byCuts=Math.max(byCuts,size-minimumCut(size,xy));cuts++;
      }
      assert(direct===byCuts,'exact two-row cut family');comparisons++;
    }
  }
  return {graphs,comparisons,cuts,enumerated};
}

console.log(JSON.stringify({exactTwo:exactTwo(),joint:[[1,1,0],[1,2,1],[2,2,0]].map(a=>jointExample(...a)),saturated:[[1,1,0],[1,2,1],[2,2,0]].map(a=>jointExample(...a,true))},null,2));
