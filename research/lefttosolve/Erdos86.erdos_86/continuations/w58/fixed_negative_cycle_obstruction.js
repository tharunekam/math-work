'use strict';

// Each edge slot is ordered first by axis, then by lower binary endpoint.
function cube(n) {
  const N=1<<n,edges=[],ids=new Map();
  for(let i=0;i<n;++i)for(let x=0;x<N;++x)if(!(x&(1<<i))){
    ids.set(i*N+x,edges.length);edges.push([x,x^(1<<i),i]);
  }
  const edge=(x,i)=>ids.get(i*N+(x&~(1<<i)));
  const faces=[];
  for(let x=0;x<N;++x)for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)
    if(!(x&((1<<i)|(1<<j))))faces.push([edge(x,i),edge(x,j),edge(x^(1<<i),j),edge(x^(1<<j),i)]);
  return {n,N,edges,edge,faces};
}
function count(x){let a=0;for(;x;x&=x-1)++a;return a;}
function verify(ok,msg){if(!ok)throw Error(msg);}
function link(c,H,T,x){
  const rows=Array(c.n).fill(0),marked=[];
  for(let i=0;i<c.n;++i)if(T[c.edge(x,i)])marked.push(i);
  for(const i of marked)for(const j of marked)if(i<j&&H[c.edge(x^(1<<i),j)]&&H[c.edge(x^(1<<j),i)]){
    rows[i]|=1<<j;rows[j]|=1<<i;
  }
  return {rows,marked};
}
function cliqueCounts(c,L){
  const a=Array(c.n+1).fill(0);
  const U=L.marked.reduce((s,i)=>s|(1<<i),0);
  for(let q=U;q;q=(q-1)&U){
    let ok=true;
    for(const i of L.marked)if((q&(1<<i))&&((q&~(1<<i))&~L.rows[i])){ok=false;break;}
    if(ok)++a[count(q)];
  }
  return a;
}
function signed(c,x,i){return count(x&((1<<i)-1))%2?-1:1;}
function rim(c,H,T,x,i,j,k){
  const dirs=[j,i,k,j,i,k];let at=x^(1<<i),sg=1;
  if(![i,j,k].every(d=>T[c.edge(x,d)]))return false;
  for(const d of dirs){if(!H[c.edge(at,d)])return false;sg*=signed(c,at,d);at^=1<<d;}
  verify(at===(x^(1<<i))&&sg===-1,'negative signed rim');return true;
}
function small(){
  const c=cube(3),N=c.edges.length,all=(1<<N)-1;
  const F=c.faces.map(f=>f.reduce((s,e)=>s|(1<<e),0));
  const report={freeGraphs:0,markedGraphs:0,rootSubsets:0,conflictPairs:0,rootedTriangles:0};
  for(let h=0;h<=all;++h){
    if(F.some(f=>(f&h)===f))continue;++report.freeGraphs;
    const H=c.edges.map((_,e)=>Boolean(h&(1<<e))),m=all^h;
    const pairMasks=c.faces.map((f,k)=>{
      const a=f.filter(e=>!H[e]);return a.length===2&&c.edges[a[0]][2]!==c.edges[a[1]][2]?(F[k]&m):0;
    }).filter(Boolean);
    // Cache rooted tables for all possible local choices at each of eight roots.
    const cache=Array.from({length:c.N},(_,x)=>Array.from({length:8},(_,mask)=>{
      const T=Array(N).fill(false);
      for(let i=0;i<3;++i)if(mask&(1<<i))T[c.edge(x,i)]=true;
      const L=link(c,H,T,x),a=cliqueCounts(c,L);
      const sum=L.marked.reduce((s,i)=>s+L.marked.reduce((b,j)=>b+
        Number(i<j&&(L.rows[i]&(1<<j))!==0)*count(L.rows[i]&L.rows[j]),0),0);
      verify(sum===3*a[3],'sum of neighborhood edges');
      verify(a[3]===Number(rim(c,H,T,x,0,1,2)),'triangle equals marked negative rim');
      return [a[2],a[3]];
    }));
    for(let T=m;;T=(T-1)&m){
      let pairs=0,tr=0;
      for(let x=0;x<c.N;++x){let mask=0;
        for(let i=0;i<3;++i)if(T&(1<<c.edge(x,i)))mask|=1<<i;
        pairs+=cache[x][mask][0];tr+=cache[x][mask][1];}
      verify(pairs===pairMasks.filter(q=>(T&q)===q).length,'one common root for each marked two-face');
      ++report.markedGraphs;report.rootSubsets+=c.N;report.conflictPairs+=pairs;report.rootedTriangles+=tr;
      if(T===0)break;
    }
  }
  return report;
}
function layers(n){
  const c=cube(n),H=c.edges.map(([x])=>count(x)%2===0),T=H.map(a=>!a);
  const total=Array(n+1).fill(0);
  for(let x=0;x<c.N;++x){
    const L=link(c,H,T,x),k=L.marked.length,Hall=cliqueCounts(c,L);
    let b=k;
    for(let i=1;i<=n;++i){
      verify(Hall[i]===b,'complete marked link in layer example');total[i]+=b;
      b=b*(k-i)/(i+1);
    }
  }
  return {n,count:total.slice(2)};
}
function detouredSquare(){
  const c=cube(6),H=c.edges.map(()=>false),base=[0,1,3,2],dirs=[0,1,0,1];
  const order=[];let sg=1;
  for(let k=0;k<4;++k){
    const d=dirs[k],j=2+k,x=base[k];let at=x;
    for(const t of [j,d,j]){const e=c.edge(at,t);verify(!H[e],'distinct ear edges');H[e]=true;
      order.push(at);sg*=signed(c,at,t);at^=1<<t;}
    verify(at===base[(k+1)%4],'detour endpoint');
  }
  verify(new Set(order).size===12&&sg===-1,'simple negative twelve-cycle');
  verify(base.every((x,k)=>!H[c.edge(x,dirs[k])]),'empty core square');
  verify(c.faces.every(f=>!f.every(e=>H[e])),'square-free twelve-cycle fixture');
  let positive=0;
  for(let x=0;x<64;++x)for(let i=0;i<6;++i)for(let j=i+1;j<6;++j)for(let k=j+1;k<6;++k)
    if(rim(c,H,H.map(()=>true),x,i,j,k))++positive;
  verify(positive===0,'no six-rim in a lone twelve-cycle');
  return {dimension:6,edges:H.filter(Boolean).length,simpleVertices:new Set(order).size,sign:sg,rootedSixRims:positive};
}
console.log(JSON.stringify({markedCube:small(),rankExamples:[4,5,6,7,8].map(layers),detouredSquare:detouredSquare()},null,2));
