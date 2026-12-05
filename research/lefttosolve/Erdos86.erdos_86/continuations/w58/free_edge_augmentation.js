'use strict';

function verify(condition, claim) {
  if (!condition) throw Error(claim);
}
function pop(x) {
  let result = 0;
  for (; x; x &= x-1) ++result;
  return result;
}
function choose(n,k) {
  if (k<0 || n<k) return 0;
  let c=1;
  for (let i=1; i<=k; ++i) c=c*(n-i+1)/i;
  return c;
}
function cube(n) {
  const size=1<<n, edges=[], lookup=new Map();
  function id(x,i) { return lookup.get(i*size+(x & ~(1<<i))); }
  for(let i=0;i<n;++i) for(let x=0;x<size;++x) if(!(x&(1<<i))) {
    lookup.set(i*size+x,edges.length);
    edges.push([x,x^(1<<i),i]);
  }
  const faces=[], incident=edges.map(()=>[]);
  for(let i=0;i<n;++i) for(let j=i+1;j<n;++j) for(let x=0;x<size;++x) {
    if(x&((1<<i)|(1<<j))) continue;
    const f=[id(x,i),id(x,j),id(x^(1<<i),j),id(x^(1<<j),i)];
    faces.push(f); for(const e of f) incident[e].push(f);
  }
  return {n,size,edges,id,faces,incident};
}
function detours(c,H,e) {
  return c.incident[e].filter(f=>f.every(j=>j===e||H[j]));
}
function rankExtension(c) {
  const {n,size,edges}=c;
  const H=edges.map(([x])=>pop(x)%2===0), G=H.slice();
  let expected=0;
  for(let k=1;k<n;k+=2) {
    expected+=Math.min(choose(n,k),choose(n,k+1));
    const upper=new Int32Array(size).fill(-1);
    function augment(x,seen) {
      for(let i=0;i<n;++i) if(!(x&(1<<i))) {
        const y=x|(1<<i);
        if(seen[y]) continue;
        seen[y]=1;
        if(upper[y]<0||augment(upper[y],seen)) {upper[y]=x; return true;}
      }
      return false;
    }
    for(let x=0;x<size;++x) if(pop(x)===k) augment(x,new Uint8Array(size));
    for(let y=0;y<size;++y) if(upper[y]>=0) G[c.id(upper[y],Math.log2(y^upper[y]))]=true;
  }
  const missing=edges.filter((_,e)=>!H[e]).length;
  verify(missing*2===edges.length,'rank base density');
  for(let e=0;e<H.length;++e) if(!H[e]) verify(!detours(c,H,e).length,'free rank vacancy');
  verify(c.faces.every(f=>!f.every(e=>G[e])),'rank extension square');
  const gained=G.filter((yes,i)=>yes&&!H[i]).length;
  verify(gained===expected && gained<=size/2,'rank maximum matching size');
  const hist=[0,0,0];
  for(let e=0;e<G.length;++e) if(!G[e]) {
    const d=detours(c,G,e).length;
    verify(d===1||d===2,'rank extension detour multiplicity'); ++hist[d];
  }
  return {H,G,rank:{free:missing,gained,oneDetour:hist[1],twoDetours:hist[2]}};
}
// Count by actually enumerating every coordinate face and testing its squares.
function faceCounts(c,H) {
  const {n,size,edges,incident}=c,missing=edges.map((_,e)=>!H[e]);
  const ds=edges.map((_,e)=>missing[e]?detours(c,H,e).length:0);
  let facesChecked=0, freeObserved=0;
  for(let m=1;m<=n;++m){
    let total=0;
    for(let S=1;S<size;++S) if(pop(S)===m) for(let u=0;u<size;++u) if(!(u&S)){
      ++facesChecked;
      const inside=e=>(S&(1<<edges[e][2]))!==0 && (edges[e][0]&~S)===u;
      for(let e=0;e<edges.length;++e) if(missing[e]&&inside(e)) {
        if(!incident[e].some(f=>f.every(inside)&&f.every(q=>q===e||H[q]))) ++total;
      }
    }
    const exact=ds.reduce((a,d,e)=>a+(missing[e]?choose(n-1-d,m-1):0),0);
    verify(total===exact,'hypergeometric free count');freeObserved+=total;
  }
  return {facesChecked,freeObserved};
}
function greedy(c,phase) {
  let x=phase>>>0;const order=c.edges.map((_,e)=>e), H=order.map(()=>false);
  for(let i=order.length-1;i;--i){
    x=(Math.imul(1664525,x)+1013904223)>>>0;
    const j=Math.floor(x/4294967296*(i+1));[order[i],order[j]]=[order[j],order[i]];
  }
  for(const e of order.slice(0,Math.floor(order.length*.7))) if(!detours(c,H,e).length)H[e]=true;
  return H;
}
function sharpStar(c){
  const H=c.edges.map(([x])=>pop(x)===1);
  for(let e=0;e<H.length;++e)if(!H[e]&&c.edges[e][0]!==0&&!detours(c,H,e).length)H[e]=true;
  const U=c.edges.map((_,e)=>e).filter(e=>!H[e]&&!detours(c,H,e).length);
  verify(U.length===c.n&&U.every(e=>c.edges[e][0]===0),'sharp star support');
  for(let i=0;i<U.length;++i)for(const q of U.slice(i+1)){
    const p=U[i];
    verify(c.incident[p].some(f=>f.includes(q)&&f.every(e=>H[e]||e===p||e===q)),'star pair conflict');
  }
  return {free:U.length,maximumGain:1};
}

// Select a pair in each square that could become complete.
function partition(c,H) {
  const free=c.edges.map((_,e)=>!H[e]&&!detours(c,H,e).length);
  const conflict=c.edges.map(()=>new Set()), color=new Int16Array(H.length).fill(-1);
  for(const f of c.faces) {
    const holes=f.filter(e=>!H[e]);
    verify(holes.length>0,'original square');
    if(!holes.every(e=>free[e]))continue;
    verify(holes.length>=2,'two free sides required');
    const [a,b]=holes;conflict[a].add(b);conflict[b].add(a);
  }
  let count=0;
  for(let e=0;e<H.length;++e) if(free[e]) {
    ++count;
    verify(conflict[e].size<=c.n-1,'square degree bound');
    const used=new Set([...conflict[e]].map(q=>color[q]));
    let i=0;while(used.has(i))++i;verify(i<c.n,'color range');color[e]=i;
  }
  for(let i=0;i<c.n;++i)verify(c.faces.every(f=>!f.every(e=>H[e]||color[e]===i)),'joint augmentation');
  return count;
}
function markedSmall(n) {
  const c=cube(n),N=c.edges.length,all=(1<<N)-1,fc=c.faces.map(f=>f.reduce((s,e)=>s|(1<<e),0));
  let graphs=0,markings=0,restrictions=0,freeIncidences=0,selectorTrials=0;
  const phases=Array.from({length:1<<n},(_,s)=>c.edges.reduce((a,[x,y,i],e)=>
    ((pop(x)%2)===((s>>i)&1))?a|(1<<e):a,0));
  for(let h=0;h<=all;++h) {
    if(fc.some(f=>(h&f)===f))continue;
    ++graphs;const H=c.edges.map((_,e)=>Boolean(h&(1<<e))),U=H.reduce((a,has,e)=>
      !has&&!detours(c,H,e).length?a|(1<<e):a,0);
    freeIncidences+=partition(c,H);
    const ds=c.edges.map((_,e)=>H[e]?0:detours(c,H,e).length),missing=all^h;
    const pairs=c.faces.map((f,k)=>{
      const q=f.filter(e=>!H[e]);
      return q.length===2&&c.edges[q[0]][2]!==c.edges[q[1]][2]?(fc[k]&missing):0;
    }).filter(Boolean);
    for(let T=missing;;T=(T-1)&missing) {
      ++markings;
      const A=pairs.filter(q=>(T&q)===q).length;
      let sumKept=0;
      for(const M of phases) {
        let add=U&T&M;
        for(const f of fc)if(((h|add)&f)===f){const old=add&f;add^=old&(-old);}
        verify(fc.every(f=>((h|add)&f)!==f),'repair phase');
        sumKept+=pop(add);++selectorTrials;
      }
      verify(4*sumKept>=phases.length*(2*pop(U&T)-A),'expected selector lower bound');
      for(let m=2;m<=n;++m){
        const ex=m===2?3:9, faceCount=choose(n,m)*(1<<(n-m));
        const thetaNum=ds.reduce((a,d,e)=>a+((T&(1<<e))?choose(n-1-d,m-1):0),0);
        verify(4*(faceCount*ex-pop(h)*choose(n-1,m-1))>=2*thetaNum-A*choose(n-2,m-2),'marked restriction inequality');
        ++restrictions;
      }
      if(!T)break;
    }
  }
  return {n,graphs,freeIncidences,markings,selectorTrials,restrictions};
}
const report=[];
for(let n=2;n<=9;++n){
  const c=cube(n),{H,G,rank}=rankExtension(c),sample=greedy(c,831);
  const row={n,rank,star:sharpStar(c),partitionFree:[H,G,sample].map(h=>partition(c,h))};
  if(n<=6)row.conditional=[H,G,sample].map(h=>faceCounts(c,h));
  report.push(row);
}
console.log(JSON.stringify({dimensions:report,marked:[1,2,3].map(markedSmall),oneDimensionalStar:sharpStar(cube(1))},null,2));
