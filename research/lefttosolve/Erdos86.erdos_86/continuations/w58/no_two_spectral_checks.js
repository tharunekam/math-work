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

/* If each vertex meets at most one empty square, empties are one parallel
   family and the four residual facets alternate with their complements. */
function singleEmptyIncidence(c,H) {
  const empty=c.faces.map((f,k)=>f.every(e=>!H[e])?k:-1).filter(k=>k>=0);
  if(!empty.length)return false;
  const incidence=Array(c.size).fill(0);
  for(const k of empty){
    const vertices=new Set(c.faces[k].flatMap(e=>c.edges[e].slice(0,2)));
    verify(vertices.size===4,'four empty-square corners');
    for(const x of vertices)++incidence[x];
  }
  if(incidence.some(b=>b>1))return false;
  const pair=[...new Set(c.faces[empty[0]].map(e=>c.edges[e][2]))].sort((a,b)=>a-b);
  verify(pair.length===2,'empty-square direction pair');
  const [i,j]=pair;
  verify(incidence.every(b=>b===1)&&empty.length===2**(c.n-2),'complete single-incidence coverage');
  for(const f of c.faces){
    const parallel=f.every(e=>c.edges[e][2]===i||c.edges[e][2]===j);
    verify(f.every(e=>!H[e])===parallel,'precisely one parallel empty family');
    if(!parallel)verify((f.reduce((a,e)=>a+H[e],0)&1)===1,'all other faces odd');
  }
  verify(c.edges.every(([, ,k],e)=>(k!==i&&k!==j)||H[e]===0),'both empty directions absent');
  for(let x=0;x<c.size;++x)for(let k=0;k<c.n;++k)if(k!==i&&k!==j){
    verify(H[c.id(x^(1<<i),k)]===1-H[c.id(x,k)],'first facet complement');
    verify(H[c.id(x^(1<<j),k)]===1-H[c.id(x,k)],'second facet complement');
  }
  verify(H.reduce((a,h)=>a+h,0)===(c.n-2)*2**(c.n-2),'exact density of classified graphs');
  return true;
}


/* Complete from one empty-free facet. The opposite horizontal sign becomes
   -D(x)*C(x,y)*D(y), with the original rung signing D. */
function coveredFacetCompletion(c,H) {
  let chosen=null;
  for(let axis=0;axis<c.n&&chosen===null;++axis)for(let side=0;side<2&&chosen===null;++side){
    const inside=c.faces.filter(f=>f.every(e=>c.edges[e].slice(0,2).every(x=>((x>>axis)&1)===side)));
    if(inside.every(f=>f.reduce((a,e)=>a+H[e],0)!==0))chosen={axis,side};
  }
  if(chosen===null)return null;
  const {axis,side}=chosen,M=H.slice(),sign=e=>2*H[e]-1;
  for(let e=0;e<c.edges.length;++e){
    const[x,y,k]=c.edges[e];
    if(k===axis||((x>>axis)&1)===side)continue;
    const xx=x^(1<<axis),yy=y^(1<<axis);
    const value=-sign(c.id(xx,axis))*sign(c.id(xx,k))*sign(c.id(yy,axis));
    M[e]=(value+1)/2;
  }
  verify(M.every((v,e)=>v===0||v===1),'completion signs');
  verify(M.every((v,e)=>v>=H[e]),'completion dominates the original graph');
  verify(c.faces.every(f=>(f.reduce((a,e)=>a+M[e],0)&1)===1),'all completed squares odd');
  verify(c.edges.every(([x,y,k],e)=>(k!==axis&&((x>>axis)&1)!==side)||M[e]===H[e]),
    'chosen facet and rungs unchanged');
  return {axis,side,added:M.reduce((a,v,e)=>a+v-H[e],0)};
}


function signedDegreeAudit(c,H) {
  const n=c.n,N=c.size,degree=c.incident.map(row=>row.reduce((sum,[,e])=>sum+H[e],0));
  const t=degree.map(d=>2*d-n),B=Array.from({length:N},()=>[]),empty=[];
  for(const f of c.faces)if(f.every(e=>H[e]===0)){
    const [x,,i]=c.edges[f[0]],j=c.edges[f[1]][2],xi=x^(1<<i),xj=x^(1<<j),xij=xi^(1<<j);
    const corners=[x,xi,xj,xij];empty.push(corners);
    B[x].push(xij);B[xij].push(x);B[xi].push(xj);B[xj].push(xi);
    verify(corners.reduce((sum,v)=>sum+degree[v],0)<=2*n-4,'exact empty-corner degree bound');
  }
  const b=B.map(row=>row.length),applyA=u=>c.incident.map(row=>row.reduce((sum,[y,e])=>sum+(2*H[e]-1)*u[y],0));
  for(let x=0;x<N;x++){
    const row=new Int16Array(N);
    for(const [y,e] of c.incident[x])for(const [z,f] of c.incident[y])
      row[z]+=(2*H[e]-1)*(2*H[f]-1);
    const expected=new Int16Array(N);expected[x]=n;
    for(const y of B[x])expected[y]+=2;
    verify(row.every((value,y)=>value===expected[y]),'full signed adjacency square identity');
  }
  const Ab=applyA(b),Bt=B.map(row=>row.reduce((sum,y)=>sum+t[y],0));
  verify(Ab.every((value,x)=>value===Bt[x]),'signed adjacency commutes on the degree vector');
  const Bb=B.map(row=>row.reduce((sum,y)=>sum+b[y],0));
  const norm=b.reduce((sum,value)=>sum+value*value,0),
    energy=b.reduce((sum,value,x)=>sum+value*Bb[x],0),
    AbNorm=Ab.reduce((sum,value)=>sum+value*value,0);
  verify(energy>=norm,'integer empty-degree energy improvement');
  verify((energy===norm)===b.every(value=>value<=1),'equality characterizes a matching empty graph');
  verify(AbNorm===n*norm+2*energy,'exact signed degree energy identity');
  if(!empty.length)return {empty:false,matching:false,lowDegreeEmptyVertices:0};
  const a=-Math.min(...t.filter((_,x)=>b[x]>0)),M=Math.max(a,3*a-8);
  verify(a>=2,'empty face forces a signed degree at most negative two');
  verify(t.every((value,x)=>b[x]===0||(value>=-a&&value<=3*a-8)),'empty-incidence signed degree interval');
  verify(Bt.every((value,x)=>Math.abs(value)<=M*b[x]),'pointwise empty-degree transport');
  verify(AbNorm<=M*M*norm,'transport energy cap');
  verify(M*M>=n+2,'non-strict improved irrational degree bound');
  verify(M*M*N>=n*N+2*b.reduce((sum,value)=>sum+value,0),'spectral empty-face density bound');
  if(n>=3)verify(M*M>n+2,'strict improved irrational degree bound');
  if(b.every(value=>value<=1))verify((a-2)*(a-2)>=n-2,'single-incidence lower bound');
  if(n<=24)verify(a*a>n,'uniform-weight cone test cannot be feasible through dimension 24');
  let lowDegreeEmptyVertices=0;
  for(let x=0;x<N;x++)if(b[x]>0&&degree[x]<=1){
    ++lowDegreeEmptyVertices;
    verify(c.incident[x].some(([,e])=>H[e]===0&&
      !c.edgeFaces[e].some(k=>c.faces[k].every(f=>f===e||H[f]===1))),
      'empty-incident degree at most one forces an unsaturated incident edge');
  }
  if(n<=7)verify(lowDegreeEmptyVertices>0,'localized obstruction to saturation through dimension seven');
  return {empty:true,matching:b.every(value=>value<=1),lowDegreeEmptyVertices};
}
function emptyRungEqualityReplay(){
  const allowed=value=>value===0||value===1||value===3;
  const pairs=[[0,1],[0,2],[1,3],[2,3]];
  const report={assignments:256,allowed:0,twoRungs:0,adjacentPair:0,diagonalPair:0};
  for(let mask=0;mask<256;mask++){
    const rung=Array.from({length:4},(_,i)=>(mask>>i)&1),
      top=Array.from({length:4},(_,i)=>(mask>>(i+4))&1);
    if(!pairs.every(([i,j],e)=>allowed(rung[i]+rung[j]+top[e]))||
      !allowed(top.reduce((a,b)=>a+b,0)))continue;
    ++report.allowed;
    const count=rung.reduce((a,b)=>a+b,0);
    verify(count<=2,'empty-base rung cap');
    if(count!==2)continue;
    ++report.twoRungs;
    const edge=pairs.findIndex(([i,j])=>rung[i]&&rung[j]);
    if(edge>=0){
      ++report.adjacentPair;
      verify(top.every((value,e)=>value===Number(e===edge)),'adjacent-rung equality has exactly one translated edge');
      const absent=pairs.findIndex(([i,j])=>!rung[i]&&!rung[j]);
      verify(absent>=0&&top[absent]===0,'opposite side face is empty');
      verify(top.every((value,e)=>e===edge||value===0),'all transverse rungs of that side face vanish');
    }else{
      ++report.diagonalPair;
      verify(top.every(value=>value===0),'diagonal-rung equality translates the empty face');
    }
  }
  verify(report.allowed===27&&report.twoRungs===6&&report.adjacentPair===4&&report.diagonalPair===2,
    'complete eight-bit equality census');
  return report;
}

function catalogue(n,masks) {
  const c=cube(n),report={n,count:masks.length,byEdges:{},balanced:0,saturated:0,saturatedWithEmpty:0,singleEmptyIncidence:0,
    facetCompletion:{eligible:0,strict:0,maxAdded:0},
    signedDegreeAudit:{matrices:0,emptyGraphs:0,matchingEmptyGraphs:0,nonmatchingEmptyGraphs:0,emptyLowDegreeVertices:0}};
  for(const h of masks) {
    const H=bits(c,h),s=stats(c,H);
    verify(s.histogram[2]===0&&s.histogram[4]===0,'catalogue face condition');
    const audit=signedDegreeAudit(c,H);++report.signedDegreeAudit.matrices;
    report.signedDegreeAudit.emptyLowDegreeVertices+=audit.lowDegreeEmptyVertices;
    if(audit.empty){++report.signedDegreeAudit.emptyGraphs;
      ++report.signedDegreeAudit[audit.matching?'matchingEmptyGraphs':'nonmatchingEmptyGraphs'];}
    if(singleEmptyIncidence(c,H))++report.singleEmptyIncidence;
    const completed=coveredFacetCompletion(c,H);
    if(completed){++report.facetCompletion.eligible;if(completed.added)++report.facetCompletion.strict;
      report.facetCompletion.maxAdded=Math.max(report.facetCompletion.maxAdded,completed.added);
      if(s.saturated)verify(completed.added===0,'saturated graph equals its odd completion');}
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

function directedEmptyAxes(n,mask) {
  const c=cube(n),H=bits(c,BigInt('0x'+mask));
  const square=(x,j)=>[c.id(x,0),c.id(x,j),c.id(x^1,j),c.id(x^(1<<j),0)];
  const count=(x,j)=>square(x,j).reduce((a,e)=>a+H[e],0);
  const empty=Array.from({length:n-1},(_,j)=>j+1).filter(j=>count(0,j)===0);
  const rootDetours=Array.from({length:n-1},(_,j)=>j+1).filter(j=>count(0,j)===3);
  const arcs=[];
  for(const j of empty) for(const k of empty)
    if(j!==k&&count(1<<j,k)===3)arcs.push([j,k]);
  const st=stats(c,H);
  verify(st.histogram[2]===0&&st.histogram[4]===0&&phase(c,H)!==null,'valid balanced J-cycle');
  verify(JSON.stringify(empty)===JSON.stringify([1,2,3])&&
    JSON.stringify(arcs)===JSON.stringify([[1,2],[2,3],[3,1]]),'directed empty-axis cycle');
  if(n===5)verify(rootDetours.includes(4),'root missing edge has a detour');
  return {n,mask,...st,emptyAxes:empty,rootDetours,arcs};
}
function coneDomainExample() {
  const c=cube(3),H=bits(c,0x666),u=Array.from({length:8},(_,x)=>Number(x!==0&&x!==7));
  const norm=u.reduce((a,x)=>a+x*x,0),quadratic=2*c.edges.reduce((a,[x,y],e)=>a+(2*H[e]-1)*u[x]*u[y],0);
  const st=stats(c,H);
  verify(st.histogram[4]===0&&quadratic>0&&quadratic*quadratic>3*norm*norm,'cube cone violation');
  return {n:3,mask:'666',...st,normSquared:norm,quadratic,rayleighNumerator:quadratic,rayleighDenominator:norm};
}


function longEmptyAxisCycle(m,rootDetour=false) {
  const c=cube(m+1+Number(rootDetour)),H=c.edges.map(()=>0);
  for(let j=1;j<=m;++j){
    const k=j===m?1:j+1,x=1<<j;
    for(const e of[c.id(x,k),c.id(x^1,k),c.id(x^(1<<k),0)])H[e]=1;
  }
  if(rootDetour)for(const e of[c.id(0,m+1),c.id(1,m+1),c.id(1<<(m+1),0)])H[e]=1;
  const count=(x,j)=>[c.id(x,0),c.id(x,j),c.id(x^1,j),c.id(x^(1<<j),0)].reduce((a,e)=>a+H[e],0);
  const J=Array.from({length:c.n-1},(_,i)=>i+1).filter(j=>count(0,j)===0);
  const D=Array.from({length:c.n-1},(_,i)=>i+1).filter(j=>count(0,j)===3);
  const arcs=[];for(const j of J)for(const k of J)if(j!==k&&count(1<<j,k)===3)arcs.push([j,k]);
  const expected=Array.from({length:m},(_,i)=>[i+1,i+1===m?1:i+2]),st=stats(c,H);
  verify(st.edges===3*(m+Number(rootDetour))&&st.histogram[2]===0&&st.histogram[4]===0,'all-length no-two cycle faces');
  verify(JSON.stringify(J)===JSON.stringify(expected.map(a=>a[0]))&&JSON.stringify(arcs)===JSON.stringify(expected),'exact all-length cycle arcs');
  verify(JSON.stringify(D)===JSON.stringify(rootDetour?[m+1]:[]),'exact optional root detour');
  verify(phase(c,H)!==null,'balanced all-length retained paths');
  return {m,n:c.n,rootDetour,...st,emptyAxes:J,rootDetours:D,arcs};
}


function isolateFreeEmptyExample() {
 const c=cube(6),fiber=cube(4),K=bits(fiber,0xe7dbe77e),H=c.edges.map(()=>0);
 verify(fiber.incident.every(row=>row.reduce((a,[,e])=>a+K[e],0)===3),'Q4 regular fiber');
 verify(fiber.faces.every(f=>f.reduce((a,e)=>a+K[e],0)===3),'Q4 every square has three edges');
 for(let e=0;e<c.edges.length;e++){
  const[x,y,i]=c.edges[e];if(i<2)continue;
  H[e]=K[fiber.id(x>>2,i-2)]^(pop(x&3)&1);
 }
 const st=stats(c,H),degrees=c.incident.map(row=>row.reduce((a,[,e])=>a+H[e],0));
 verify(st.histogram[0]===16&&st.histogram[2]===0&&st.histogram[4]===0,'isolate-free no-two face counts');
 verify(degrees.every(d=>d===1||d===3)&&degrees.filter(d=>d===1).length===32,'isolate-free exact degrees');
 const mask=H.reduce((a,v,e)=>a|(BigInt(v)<<BigInt(e)),0n).toString(16);
 const applySigned=v=>c.incident.map(row=>row.reduce((a,[y,e])=>a+(2*H[e]-1)*v[y],0));
 const u=Array.from({length:c.size},(_,x)=>Number((pop(x&3)&1)===0));
 const Au=applySigned(u),A2u=applySigned(Au);
 const normSquared=u.reduce((a,v)=>a+v*v,0),quadratic=u.reduce((a,v,x)=>a+v*Au[x],0);
 verify(A2u.every((v,x)=>v===8*u[x]),'high singular-space test vector');
 verify(quadratic===2*normSquared&&quadratic>0,'positive Rayleigh quotient in high singular space');
 return{n:6,mask,fiberMask:'e7dbe77e',...st,degreeHistogram:degrees.reduce((a,d)=>(a[d]=(a[d]||0)+1,a),{}),
  largeSingularPositiveRayleigh:{normSquared,quadratic,singularValueSquared:8}};
}


function connectedWithEmpty(n,limit) {
  const c=cube(n),E=c.edges.length;
  let nodes=0,truncated=false;
  function components(values,allowUnknown) {
    const labels=Array(c.size).fill(-1),groups=[];
    for(let x=0;x<c.size;x++)if(labels[x]<0){
      const label=groups.length,q=[x];labels[x]=label;
      for(let t=0;t<q.length;t++)for(const[y,e]of c.incident[q[t]])
        if((allowUnknown?values[e]!==0:values[e]===1)&&labels[y]<0){
          labels[y]=label;q.push(y);
        }
      groups.push(q);
    }
    return {labels,groups};
  }
  function visit(values){
    if(++nodes>limit){truncated=true;return null;}
    let changed=true,parts;
    while(changed){
      changed=false;
      for(const face of c.faces){
        let ones=0;const unknown=[];
        for(const e of face)if(values[e]<0)unknown.push(e);else ones+=values[e];
        const possible=[];
        for(let k=0;k<=unknown.length;k++)if([0,1,3].includes(ones+k))possible.push(k);
        if(!possible.length)return null;
        if(unknown.length&&possible.length===1&&(possible[0]===0||possible[0]===unknown.length)){
          for(const e of unknown)values[e]=Number(possible[0]!==0);
          changed=true;
        }
      }
      if(components(values,true).groups.length!==1)return null;
      parts=components(values,false);
      if(parts.groups.length>1){
        for(let k=0;k<parts.groups.length;k++){
          const boundary=[];
          for(const x of parts.groups[k])for(const[y,e]of c.incident[x])
            if(values[e]<0&&parts.labels[y]!==k)boundary.push(e);
          if(!boundary.length)return null;
          if(boundary.length===1){values[boundary[0]]=1;changed=true;break;}
        }
      }
    }
    let pick=-1,best=-Infinity;
    for(let e=0;e<E;e++)if(values[e]<0){
      const[x,y]=c.edges[e];
      let score=parts.labels[x]!==parts.labels[y]?10:0;
      for(const f of c.edgeFaces[e])score+=c.faces[f].filter(q=>values[q]>=0).length;
      if(score>best){best=score;pick=e;}
    }
    if(pick<0){
      const H=Array.from(values),s=stats(c,H);
      verify(parts.groups.length===1&&s.histogram[2]===0&&s.histogram[4]===0,'connected extension');
      verify(s.histogram[0]>0,'prescribed empty face retained');
      return {mask:H.reduce((a,v,e)=>a|(BigInt(v)<<BigInt(e)),0n).toString(16),...s,balanced:phase(c,H)!==null};
    }
    for(const v of [1,0]){
      const next=values.slice();next[pick]=v;
      const found=visit(next);
      if(found||truncated)return found;
    }
    return null;
  }
  const initial=new Int8Array(E).fill(-1);
  for(const e of c.faces[0])initial[e]=0;
  const witness=visit(initial);
  return {n,nodeLimit:limit,nodes,outcome:witness?'SAT':truncated?'UNKNOWN':'UNSAT',witness};
}


/* Scope checks for the incidence-two common-axis conclusion. */
function incidenceScopeExamples() {
  const examples = [
    {n:4, mask:'c3000081', expectedMax:3},
    {n:5, mask:'8b03401301c128008d92', expectedMax:4}
  ];
  const cycle = [0,8,9,25,27,11,15,31,30,22,23,21,20,16,0];
  return examples.map(({n,mask,expectedMax}) => {
    const c = cube(n);
    const kept = bits(c,BigInt('0x'+mask));
    const incidence = Array(c.size).fill(0);
    const types = new Set();
    for (const face of c.faces) {
      if (!face.every(e => !kept[e])) continue;
      const axes = [...new Set(face.map(e => c.edges[e][2]))].sort((a,b) => a-b);
      types.add(axes.join(','));
      const corners = new Set(face.flatMap(e => c.edges[e].slice(0,2)));
      for (const x of corners) ++incidence[x];
    }
    const summary = stats(c,kept);
    verify(summary.histogram[2]===0 && summary.histogram[4]===0, 'scope example face totals');
    verify(Math.max(...incidence)===expectedMax, 'scope example incidence');
    const commonAxes = [...Array(n).keys()].filter(i =>
      [...types].every(pair => pair.split(',').map(Number).includes(i)));
    const result = {n,mask,...summary,maximumEmptyIncidence:expectedMax,
      emptyDirectionPairs:[...types].sort(),commonEmptyAxes:commonAxes};
    if (n===4) {
      verify(types.has('0,3') && types.has('1,2') && commonAxes.length===0,
        'three-incidence example has disjoint empty direction pairs');
      verify(phase(c,kept)!==null, 'four-dimensional scope example is balanced');
      return {...result,balanced:true};
    }
    let parity = 0;
    for (let k=1;k<cycle.length;++k) {
      const x=cycle[k-1], y=cycle[k], i=Math.log2(x^y);
      verify(Number.isInteger(i) && kept[c.id(x,i)]===1, 'negative cycle edge');
      parity ^= c.twist(x,i);
    }
    verify(new Set(cycle.slice(0,-1)).size===cycle.length-1 &&
      cycle[0]===cycle[cycle.length-1] && parity===1 && phase(c,kept)===null,
      'four-incidence example is switching-unbalanced');
    return {...result,balanced:false,negativeCycle:cycle,cycleSign:-1};
  });
}

const lists=[lowMasks(1),lowMasks(2),lowMasks(3)];
lists.push(fourMasks(lists[2]));
const result={catalogues:lists.map((m,i)=>catalogue(i+1,m)),fiveCube:witness(),
  saturatedEmpty:[4,5,6].map(n=>saturatedWithEmpty(n,100000)),
  boundedSaturatedEmpty:[[7,10000],[8,5000]].map(([n,limit])=>{
    const r=saturatedWithEmpty(n,limit);
    return {...r,nodeLimit:limit,outcome:r.feasible?'SAT':r.limitReached?'UNKNOWN':'UNSAT'};
  }),
  emptyAxisCycles:[directedEmptyAxes(4,'300c3068'),directedEmptyAxes(5,'30030000c00300168')],
  arbitraryLengthEmptyAxisCycles:Array.from({length:6},(_,i)=>[longEmptyAxisCycle(i+3),longEmptyAxisCycle(i+3,true)]).flat(),
  isolateFreeEmpty:isolateFreeEmptyExample(),
  unrestrictedCone:coneDomainExample(),
  emptyRungEquality:emptyRungEqualityReplay(),
  connectedEmpty:[4,5].map(n=>connectedWithEmpty(n,100000)),
  incidenceScope:incidenceScopeExamples()};
verify(result.saturatedEmpty.every(r=>!r.limitReached&&!r.feasible),'complete saturation search');
console.log(JSON.stringify(result,null,2));
