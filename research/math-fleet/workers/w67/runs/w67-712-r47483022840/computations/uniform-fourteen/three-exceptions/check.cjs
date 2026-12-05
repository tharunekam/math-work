function triples3() {
  const seen=new Set(), representatives=[];
  for(let all=0;all<=3;all++)for(let ab=0;ab<=3;ab++)for(let ac=0;ac<=3;ac++)for(let bc=0;bc<=3;bc++){
    const cells=[0,3-all-ab-ac,3-all-ab-bc,ab,3-all-ac-bc,ac,bc,all];
    if(cells.some(n=>n<0))continue;cells[0]=14-cells.reduce((s,x)=>s+x,0);
    const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
    const codes=perms.map(p=>Array.from({length:8},(_,s)=>cells[p.reduce((a,x,i)=>a+((s>>i&1)<<x),0)]).join(','));
    const key=codes.sort()[0];if(seen.has(key))continue;seen.add(key);
    const pop=s=>((s&1)>0)+((s&2)>0)+((s&4)>0);
    const labels=[];for(let s=0;s<8;s++)for(let j=0;j<cells[s];j++)labels.push(s);
    labels.sort((a,b)=>pop(b)-pop(a)||b-a);
    const triples=[0,0,0];labels.forEach((s,i)=>triples.forEach((t,j)=>{if(s>>j&1)triples[j]|=1<<i;}));
    if(new Set(triples).size!==3)continue;
    const cs=[];for(let c=1;c<16384;c++)if(triples.every(t=>t&c)){
      let minimal=true;for(let q=c;q;q&=q-1)if(triples.every(t=>t&(c^(q&-q))))minimal=false;
      if(minimal)cs.push(c);}
    representatives.push({key,labels,H:labels.map(pop),cs,triples});
  }return representatives;
}
function profilePossible(row){
  const {labels,H,cs}=row, choices=[[-2,1,1],[2,-1,-1],[-1,-1,-1,1,1,1]];
  for(const shape of choices){
    const counts=new Map(),u=[];for(const x of shape.concat(Array(14-shape.length).fill(0)))counts.set(x,1+(counts.get(x)||0));
    function signs(i){if(i<14){for(const [x,k] of counts)if(k&&(!i||labels[i]!==labels[i-1]||x>=u[i-1])){
        u.push(x);counts.set(x,k-1);if(signs(i+1))return true;counts.set(x,k);u.pop();}return false;}
      const opts=[],max=[];for(let j=0;j<14;j++){
        const sorted=u.filter((_,i)=>i!==j).sort((a,b)=>a-b),o=[];
        for(let b=2;b<=5;b++){const inn=8-u[j]-b;if(inn<0||inn>13)continue;
          const c=4*b-10-H[j]-u[j]*(u[j]+1)/2;
          const lo=Math.max(0,c-sorted.slice(13-inn).reduce((a,x)=>a+x,0));
          const hi=Math.min(10,Math.floor((4+b-2*u[j])/2),c-sorted.slice(0,inn).reduce((a,x)=>a+x,0));
          if(lo<=hi)o.push([b,lo,hi]);}
        if(!o.length)return false;opts.push(o);max.push(o[o.length-1][0]);}
      const b=[];function put(j,sum,lo,hi){
        if(lo>10||sum+2*(14-j)>42||sum+5*(14-j)<42)return false;
        for(const m of cs){let cost=0;for(let a=0;a<14;a++)if(m>>a&1)cost+=(a<j?b[a]:max[a])-1;
          if(cost<7)return false;}
        if(j===14)return sum===42&&hi>=10;
        for(const [x,l,h] of opts[j]){if(j&&labels[j]===labels[j-1]&&u[j]===u[j-1]&&x<b[j-1])continue;
          b.push(x);if(put(j+1,sum+x,lo+l,hi+h))return true;b.pop();}return false;}
      return put(0,0,0,0);}
    if(signs(0))return true;
  }return false;
}
function inner(d,cyc) {
  const n=9,full=511,parts=[7,56,448],degree=Array(n).fill(0),inside=[],cross=[],directedForbidden=parts[cyc],bounds=[],clean4=[];
  const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const mask=(1<<i)|(1<<j),a=i/3|0,b=j/3|0;
    if(a===b){if(a!==cyc)inside.push([i,j,mask]);continue;}
    const third=3-a-b;if(d[i]+d[j]+d[third*3]>10)cross.push([i,j,mask]);}
  for(let s=1;s<=full;s++){const v=[];for(let i=0;i<n;i++)if(s>>i&1)v.push(i);
    if(parts.every(t=>(s&t)!==0))bounds.push([s,v.reduce((a,j)=>a+d[j]-1,0)-7]);
    if(v.length===4&&parts.every(t=>(s&t)!==t))clean4.push(v);}
  const E=[],masks=Array(n).fill(0);let raw=0,afterCover=0,afterSquares=0;const samples=[];
  function step(k,chosen,arr,want,done){if(chosen===want){done();return;}if(arr.length-k<want-chosen)return;
    for(let i=k;i<=arr.length-(want-chosen);i++){const e=arr[i],[a,b]=e;if(degree[a]>=d[a]||degree[b]>=d[b])continue;
      degree[a]++;degree[b]++;masks[a]|=1<<b;masks[b]|=1<<a;E.push(e);
      step(i+1,chosen+1,arr,want,done);
      E.pop();masks[b]^=1<<a;masks[a]^=1<<b;degree[a]--;degree[b]--;}}
  for(const [l,c] of [[5,6],[6,5],[6,6]])step(0,0,inside,l,()=>step(0,0,cross,c,()=>{
    raw++;if(bounds.some(([s,v])=>E.reduce((z,e)=>z+((e[2]&s)===e[2]),0)>v))return;
    afterCover++;for(const [i,j,k,l] of clean4)for(const [a,b,c,d] of [[i,j,k,l],[i,k,j,l],[i,j,l,k]])if((masks[a]>>b&1)&&(masks[b]>>c&1)&&(masks[c]>>d&1)&&(masks[d]>>a&1))return;
    afterSquares++;samples.push(masks.slice());
  }));return {d,cyc,raw,afterCover,afterSquares,samples};
}
function lift(d,inner){
  const blanks=inner.concat([0,0,0,0,0]),pc=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
  const delta=d.map((b,i)=>b-pc(inner[i]));const insideEdges=inner.reduce((s,x)=>s+pc(x),0)/2,z=insideEdges-11;
  if(z!==0&&z!==1)throw Error('outside blank count');if(z){blanks[9]|=1<<10;blanks[10]|=1<<9;}
  const all=[7,56,448],pool=[[],[],[]],lim=1<<14;
  for(let s=1;s<512;s++){const p=pc(s);if(p<=2)pool[p].push(s);}
  let complete=0,afterFour=0,afterDensity=0,branches=0;const survivors=[];
  function rec(i,prev){
    if(i===14){if(delta.some(x=>x))return;complete++;
      for(let a=0;a<14;a++)for(let b=a+1;b<14;b++){
        const common=blanks[a]&blanks[b];for(let p=common;p;p&=p-1){const c=p&-p;for(let q=p&(p-1);q;q&=q-1){
          const quad=(1<<a)|(1<<b)|c|(q&-q);if(all.every(t=>(quad&t)!==t))return;}}}
      afterFour++;
      const es=new Int8Array(lim);for(let s=1;s<lim;s++){const m=s&(s-1);es[s]=es[m]+pc(blanks[31-Math.clz32(s^m)]&m);
        if(es[s]>pc(s)&&all.every(t=>(s&t)!==t))return;}
      afterDensity++;survivors.push(blanks.slice());return;}
    const want=2-(z&&i<=10?1:0);
    for(const mask of pool[want]){if(mask<prev)continue;let ok=true;for(let v=0;v<9;v++)if(mask>>v&1&&!delta[v])ok=false;if(!ok)continue;branches++;
      for(let v=0;v<9;v++)if(mask>>v&1){delta[v]--;blanks[v]|=1<<i;}
      blanks[i]|=mask;rec(i+1,z&&i===10?0:mask);blanks[i]^=mask;
      for(let v=0;v<9;v++)if(mask>>v&1){delta[v]++;blanks[v]^=1<<i;}
    }
  }rec(9,0);return {branches,complete,afterFour,afterDensity,survivors};
}
const profiles=triples3().map(r=>({key:r.key,disjoint:r.labels.every(s=>!(s&(s-1))),passes:profilePossible(r)}));
if(profiles.length!==12 || profiles.some(r=>r.disjoint!==r.passes))throw Error('profile sieve');
const cases=[[[3,3,3,3,4,4,4,4,4],0],[[3,3,3,3,4,4,4,4,4],1],[[3,3,3,3,4,4,4,4,4],2],[[3,3,4,3,3,4,4,4,4],0],[[3,3,4,3,3,4,4,4,4],2]];
const counts=cases.map(([degrees,cyclic])=>{const r=inner(degrees,cyclic);
  const expanded=r.samples.map(a=>lift(degrees,a));
  const sum=k=>expanded.reduce((n,x)=>n+x[k],0);
  return {degrees,cyclic,raw:r.raw,afterInsideCovers:r.afterCover,inside:r.afterSquares,full:sum('complete'),afterSquares:sum('afterFour'),survivors:sum('afterDensity')};});
if(counts.reduce((n,x)=>n+x.full,0)!==1637 || counts.some(x=>x.survivors))throw Error('full census');
const result={profiles,counts};

console.log(JSON.stringify(result));
