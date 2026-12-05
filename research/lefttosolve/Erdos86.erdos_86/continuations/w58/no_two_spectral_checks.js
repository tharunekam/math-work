'use strict';

// Axis-major edge slots, with lower endpoints in increasing binary order.
function verify(value, message) {
  if (!value) throw Error(message);
}
function pop(x) {
  let result=0;
  for (; x; x=(x & (x-1))>>>0) ++result;
  return result;
}
function cube(n) {
  const size=1<<n, edges=[], incident=Array.from({length:size},()=>[]), ids=new Map();
  for(let i=0;i<n;++i) for(let x=0;x<size;++x) if(!(x&(1<<i))) {
    const e=edges.length,y=x^(1<<i);
    ids.set(i*size+x,e); edges.push([x,y,i]);
    incident[x].push([y,e]); incident[y].push([x,e]);
  }
  const id=(x,i)=>ids.get(i*size+(x&~(1<<i))), faces=[], edgeFaces=edges.map(()=>[]);
  for(let i=0;i<n;++i) for(let j=i+1;j<n;++j) for(let x=0;x<size;++x) {
    if(x&((1<<i)|(1<<j))) continue;
    const face=[id(x,i),id(x,j),id(x^(1<<i),j),id(x^(1<<j),i)], k=faces.length;
    faces.push(face); for(const e of face) edgeFaces[e].push(k);
  }
  const twist=(x,i)=>pop(x&((1<<i)-1))&1;
  return {n,size,edges,incident,id,faces,edgeFaces,twist};
}
function bits(c,h) {
  return c.edges.map((_,e)=>typeof h==='bigint'?Number((h>>BigInt(e))&1n):(h>>>e)&1);
}
function phase(c,H) {
  const values=Array(c.size).fill(-1);
  for(let x=0;x<c.size;++x) if(values[x]<0) {
    values[x]=0; const queue=[x];
    for(let k=0;k<queue.length;++k) {
      const a=queue[k];
      for(const [b,e] of c.incident[a]) if(H[e]) {
        const want=values[a]^c.twist(a,c.edges[e][2]);
        if(values[b]>=0) { if(values[b]!==want) return null; }
        else {values[b]=want;queue.push(b);}
      }
    }
  }
  // Independently check every retained edge against the recovered potential.
  verify(c.edges.every(([x,y,i],e)=>!H[e]||((values[x]^values[y])===c.twist(x,i))),
    'switching potential readback');
  return values;
}
function stats(c,H) {
  const histogram=[0,0,0,0,0], witnessed=H.map(()=>false);
  for(const f of c.faces) {
    const k=f.reduce((a,e)=>a+H[e],0); ++histogram[k];
    if(k===3) witnessed[f.find(e=>!H[e])]=true;
  }
  return {edges:H.reduce((a,b)=>a+b,0),histogram,
    saturated:H.every((has,e)=>has||witnessed[e])};
}
function lowMasks(n) {
  const c=cube(n),maskFaces=c.faces.map(f=>f.reduce((a,e)=>a|(1<<e),0)),out=[];
  for(let h=0;h<2**c.edges.length;++h)
    if(maskFaces.every(f=>[0,1,3].includes(pop(h&f)))) out.push(h);
  return out;
}
function fourMasks(three) {
  const c=cube(3),d=cube(4);
  const place=(h,z)=>c.edges.reduce((v,[x,y,i],e)=>(h>>>e)&1?(v|(1<<d.id(x+8*z,i)))>>>0:v,0);
  const lower=three.map(h=>place(h,0)),upper=three.map(h=>place(h,1));
  const rungCount=Array.from({length:256},(_,r)=>c.edges.map(([x,y])=>((r>>>x)&1)+((r>>>y)&1)));
  const out=[];
  for(let a=0;a<three.length;++a) for(let b=0;b<three.length;++b) {
    const horizontal=c.edges.map((_,e)=>((three[a]>>>e)&1)+((three[b]>>>e)&1));
    for(let r=0;r<256;++r) if(horizontal.every((h,e)=>[0,1,3].includes(h+rungCount[r][e])))
      out.push((lower[a]|upper[b]|(r<<24))>>>0);
  }
  verify(new Set(out).size===out.length,'distinct facet decompositions');
  return out;
}
function catalogue(n,masks) {
  const c=cube(n),report={n,count:masks.length,byEdges:{},balanced:0,saturated:0,saturatedWithEmpty:0};
  for(const h of masks) {
    const H=bits(c,h),s=stats(c,H);
    verify(s.histogram[2]===0&&s.histogram[4]===0,'catalogue face condition');
    report.byEdges[s.edges]=(report.byEdges[s.edges]||0)+1;
    verify(phase(c,H)!==null,'balanced through dimension four'); ++report.balanced;
    if(s.saturated) {++report.saturated;if(s.histogram[0])++report.saturatedWithEmpty;}
  }
  return report;
}
function negativeCycle(c,H) {
  let best=null;
  for(let x=0;x<c.size;++x) {
    const parent=Array(2*c.size).fill(-1),queue=[x];parent[x]=x;
    for(let k=0;k<queue.length;++k) {
      const code=queue[k],a=code%c.size,oldSign=Number(code>=c.size);
      for(const [b,e] of c.incident[a]) if(H[e]) {
        const next=b+c.size*(oldSign^c.twist(a,c.edges[e][2]));
        if(parent[next]<0){parent[next]=code;queue.push(next);}
      }
    }
    const end=x+c.size;
    if(parent[end]<0)continue;
    const path=[end];
    while(path[path.length-1]!==x) path.push(parent[path[path.length-1]]);
    path.reverse();
    if(best===null||path.length<best.length)best=path.map(v=>v%c.size);
  }
  return best;
}
function witness() {
  const c=cube(5),mask='cb7140010180280c8d19',H=bits(c,BigInt('0x'+mask)),s=stats(c,H);
  verify(s.histogram[2]===0&&s.histogram[4]===0&&phase(c,H)===null,'unbalanced five-cube');
  const cycle=negativeCycle(c,H);
  verify(cycle!==null&&cycle[0]===cycle[cycle.length-1]&&
    new Set(cycle.slice(1)).size===cycle.length-1,'simple returned cycle');
  let sign=0;
  for(let j=0;j<cycle.length-1;++j){
    const x=cycle[j],y=cycle[j+1],i=Math.log2(x^y);
    verify(Number.isInteger(i)&&H[c.id(x,i)],'retained cycle edge');
    sign^=c.twist(x,i);
  }
  verify(sign===1,'negative cycle product');
  return {n:5,mask,...s,minimumNegativeCycleLength:cycle.length-1,cycle};
}
// Every leaf is a complete no-two graph. Each missing edge must have a witness.
// Propagation rejects only unsupported constraint values.
function saturatedWithEmpty(n, limit) {
  const c=cube(n),E=c.edges.length;let nodes=0,truncated=false;
  const allowed=k=>k===0||k===1||k===3;
  function search(values) {
    if(++nodes>limit){truncated=true;return null;}
    let changed=true;
    while(changed){
      changed=false;
      for(const f of c.faces){
        let ones=0;const unknown=[];
        for(const e of f)if(values[e]<0)unknown.push(e);else ones+=values[e];
        const possible=[];
        for(let k=0;k<=unknown.length;++k)if(allowed(ones+k))possible.push(k);
        if(!possible.length)return null;
        if(unknown.length&&possible.length===1&&(possible[0]===0||possible[0]===unknown.length)){
          for(const e of unknown)values[e]=Number(possible[0]!==0);
          changed=true;
        }
      }
      for(let e=0;e<E;++e)if(values[e]===0){
        const possible=c.edgeFaces[e].filter(k=>c.faces[k].every(q=>q===e||values[q]!==0));
        if(!possible.length)return null;
        if(possible.length===1)for(const q of c.faces[possible[0]])
          if(q!==e&&values[q]<0){values[q]=1;changed=true;}
      }
    }
    let pick=-1,remaining=Infinity;
    for(const f of c.faces){
      const left=f.filter(e=>values[e]<0);
      if(left.length&&left.length<remaining){remaining=left.length;pick=left[0];}
    }
    if(pick<0){
      const v=Array.from(values),s=stats(c,v);
      verify(s.saturated&&s.histogram[0]>0&&s.histogram[2]===0&&s.histogram[4]===0,'CSP solution readback');
      return v;
    }
    for(const value of [1,0]){
      const next=values.slice();next[pick]=value;
      const result=search(next);if(result||truncated)return result;
    }
    return null;
  }
  const initial=new Int8Array(E).fill(-1);
  for(const e of c.faces[0])initial[e]=0;
  if(n>=6){
    // Each of four empty sides has a distinct witness axis, so the choice
    // 2,3,4,5 is exhaustive up to an isometry fixing the first two axes.
    const boundary=[[0,0],[0,1],[1,1],[2,0]];
    for(let t=0;t<4;++t){
      const [x,i]=boundary[t],j=t+2;
      for(const e of [c.id(x,j),c.id(x^(1<<i),j),c.id(x^(1<<j),i)])initial[e]=1;
    }
  }
  const result=search(initial);
  return {n,nodes,limitReached:truncated,feasible:result!==null};
}
const lists=[lowMasks(1),lowMasks(2),lowMasks(3)];
lists.push(fourMasks(lists[2]));
const result={catalogues:lists.map((m,i)=>catalogue(i+1,m)),fiveCube:witness(),
  saturatedEmpty:[4,5,6].map(n=>saturatedWithEmpty(n,100000))};
verify(result.saturatedEmpty.every(r=>!r.limitReached&&!r.feasible),'complete saturation search');
console.log(JSON.stringify(result,null,2));
