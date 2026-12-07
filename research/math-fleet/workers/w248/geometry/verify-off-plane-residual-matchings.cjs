'use strict';
const fs = require('node:fs');
const path = require('node:path');
const zlib = require('node:zlib');
const crypto = require('node:crypto');
function readEnvelope(filename) {
  const envelope=JSON.parse(fs.readFileSync(filename));
  const raw=zlib.gunzipSync(Buffer.from(envelope.gzip_base64,'base64'));
  if(crypto.createHash('sha256').update(raw).digest('hex')!==envelope.sha256)throw Error('source hash '+filename);
  return raw.toString().trimEnd().split('\n').map(JSON.parse);
}
function residualPlaneHall(n,G,superlevel=G,details=false) {
 const mod=v=>(v%n+n)%n,pack=g=>g.reduce((k,v)=>k*n+v,0),ban=new Set(superlevel.map(pack));
 const planar=([a,b,c,d])=>a===d||(a+d)%n===0;
 const clean=([a,b,c,d])=>[b+c,b-c,a+d+c,a+d-c,a-d+c,a-d-c].every(v=>mod(v)!==0);
 function moves([a,b,c,d]){return [[b,mod(-a),d,mod(-c)],[mod(-b),a,mod(-d),c],[a,mod(b+a),c,mod(d+c)],[a,mod(b-a),c,mod(d-c)],[mod(-c),mod(-d),a,b],[c,d,mod(-a),mod(-b)],[mod(a+c),mod(b+d),c,d],[mod(a-c),mod(b-d),c,d]];}
 const P=G.filter(planar),X=G.filter(x=>!planar(x));const es=X.map(g=>[...new Set(moves(g).filter(h=>clean(h)&&!ban.has(pack(h))).map(pack))]);
 const M=new Map(),mate=Array(X.length).fill(-1);function add(i,used){for(const y of es[i])if(!used.has(y)){used.add(y);const j=M.get(y);if(j===undefined||add(j,used)){M.set(y,i);mate[i]=y;return true;}}return false;}
 let count=0;for(let i=0;i<X.length;i++)if(add(i,new Set()))count++;
 const o={n,rankMass:G.length,plane:P.length,offPlane:X.length,cleanCandidates:new Set(es.flat()).size,matched:count,zero:es.filter(e=>!e.length).length};
 if(details){o.unmatched=X.filter((g,i)=>mate[i]<0);if(o.zero)o.noPrivate=X.filter((g,i)=>!es[i].length);}
 return o;
}
function congruenceOffPlane(n,G,upper=G){
 const base=([a,b,c,d])=>a===d||(a+d)%n===0,off=G.filter(x=>!base(x));
 if(!off.length)return {q:1,off:0,patterns:[],upperClasses:0};
 const qs=[];for(let q=3;q<n;q++)if(n%q===0)qs.push(q);qs.push(n);
 for(const q of qs){
  const m=x=>(x%q+q)%q,pk=g=>g.reduce((k,v)=>k*q+v,0),red=g=>g.map(m),clean=([a,b,c,d])=>[b+c,b-c,a+d+c,a+d-c,a-d+c,a-d-c].every(v=>m(v)!==0);
  const mk=([a,b,c,d])=>[[b,m(-a),d,m(-c)],[m(-b),a,m(-d),c],[a,m(b+a),c,m(d+c)],[a,m(b-a),c,m(d-c)],[m(-c),m(-d),a,b],[c,d,m(-a),m(-b)],[m(a+c),m(b+d),c,d],[m(a-c),m(b-d),c,d]];
  const srcs=[...new Map(off.map(g=>{const p=red(g);return [pk(p),p];})).values()],forbid=new Set(upper.map(g=>pk(red(g))));
  const E=srcs.map(g=>mk(g).map((v,i)=>[pk(v),i,clean(v)]).filter(([k,i,valid])=>valid&&!forbid.has(k)).map(([k,i])=>[k,i]));
  const M=new Map(),out=[];function add(i,seen){for(const[y,e]of E[i])if(!seen.has(y)){seen.add(y);const j=M.get(y);if(j===undefined||add(j,seen)){M.set(y,i);out[i]=e;return true;}}return false;}
  let success=true;for(let i=0;i<E.length;i++)if(!add(i,new Set())){success=false;break;}if(success)return {q,off:off.length,upperClasses:forbid.size,patterns:srcs.map((g,i)=>[g,out[i]])};
 }
 return null;
}
function fixedPlanarResidual(n,rank,G,upper) {
 const m=x=>(x%n+n)%n,pack=g=>g.reduce((v,a)=>v*n+a,0),set=new Set(G.map(pack)),high=new Set(upper.map(pack)),dec=g=>!high.has(pack(g));
 const neg=g=>g.map(x=>m(-x));const S=([a,b,c,d])=>[b,m(-a),d,m(-c)],Sleft=([a,b,c,d])=>[m(-c),m(-d),a,b],T=([a,b,c,d],e)=>[a,m(b+e*a),c,m(d+e*c)],Tleft=([a,b,c,d],e)=>[m(a+e*c),m(b+e*d),c,d];
 const pType=([a,b,c,d])=>a===d||m(a+d)===0, reserved=new Map();let srcPlan=0,gspecial=0,invalid=null;
 const add=(g,v)=>{if(!dec(g))throw Error('predecessor rank');const k=pack(g);reserved.set(k,(reserved.get(k)??0)+v);};
 const off=[];
 for(const g of G){
  if(!pType(g)){off.push(g);continue;}srcPlan++;const[a,b,c,d]=g;
  const axis=a===d&&(a===1||a===n-1);
  if(axis&&!c){if(dec(S(g)))add(S(g),12);else{if(a!==1||Math.min(b,n-b)!==rank)throw Error('pure ax');add(T(g,b<=n/2?-1:1),12);}continue;}
  if(axis&&!b&&dec(S(g))){add(S(g),12);continue;}
  let eta=m(a+d)===0?-1:1;
  if(a===0&&d===0&&(b===c||m(b+c)===0)){
    const z=neg(S(g)); // g S^{-1}
    const lambda=z[0]===z[3]?1:-1, C=T(S(T(z,1)),1);
    eta=set.has(pack(C))||set.has(pack(neg(C)))?lambda:-lambda;gspecial++;
  }
  const ys=[[S(g),'s'],[T(g,1),1],[T(g,-1),-1]].filter(([h])=>dec(h));if(!ys.length)throw Error('empty right');
  for(const [h,e]of ys){const v=6/ys.length;add(h,v);add(e==='s'?Sleft(g):Tleft(g,eta===1?e:-e),v);}
 }
 const loads=[...reserved.values()],maxLoad=loads.length?Math.max(...loads):0;
 if(maxLoad>12)return {n,rank,whole:G.length,plan:srcPlan,off:off.length,maxLoad,failure:'preset planar weights'};
 const ys=[],ym=new Map();
 const es=off.map(g=>{
  let v=[S(g),neg(S(g)),T(g,1),T(g,-1),Sleft(g),neg(Sleft(g)),Tleft(g,1),Tleft(g,-1)].filter(dec).map(pack);
  return [...new Set(v)].filter(k=>(reserved.get(k)??0)<12).map(k=>{if(!ym.has(k)){ym.set(k,ys.length);ys.push(k);}return ym.get(k);});
 });
 const so=0,sink=1+off.length+ys.length,A=Array.from({length:sink+1},()=>[]);
 function edge(u,v,c){const j=A[u].length,k=A[v].length;A[u].push({to:v,cap:c,rev:k});A[v].push({to:u,cap:0,rev:j});}
 es.forEach((ed,i)=>{edge(so,i+1,12);ed.forEach(y=>edge(i+1,1+off.length+y,12));});
 ys.forEach((key,i)=>edge(1+off.length+i,sink,12-(reserved.get(key)??0)));
 let flow=0;
 while(true){const lv=Array(A.length).fill(-1),q=[so],next=Array(A.length).fill(0);lv[so]=0;
  for(let i=0;i<q.length;i++)for(const e of A[q[i]])if(e.cap>0&&lv[e.to]<0){lv[e.to]=lv[q[i]]+1;q.push(e.to);}
  if(lv[sink]<0)break;
  function send(u,h){if(u===sink)return h;for(;next[u]<A[u].length;next[u]++){const e=A[u][next[u]];if(e.cap<=0||lv[e.to]!==lv[u]+1)continue;const x=send(e.to,Math.min(e.cap,h));if(x>0){e.cap-=x;A[e.to][e.rev].cap+=x;return x;}}return 0;}
  while(true){let a=send(so,1e8);if(!a)break;flow+=a;}
 }
 return {n,rank,whole:G.length,plan:srcPlan,off:off.length,intersectionAssignments:gspecial,planarSupport:reserved.size,maxLoad,unitDenominator:12,residualFlow:flow,requested:12*off.length,shortfall:12*off.length-flow,zeroCapacitySources:es.filter(g=>g.length===0).length};
}
function compare(worker){const base=path.join(worker,'enumeration','row-fiber'),terminal=[],upper=[];for(const f of fs.readdirSync(base).sort())if(/^signed-row-fibers-.*\.json$/.test(f))for(const r of readEnvelope(path.join(base,f))){if(r.n<1025||r.n>1340||r.n%2===0)continue;const x=residualPlaneHall(r.n,r.terminal),q=congruenceOffPlane(r.n,r.terminal);terminal.push({n:r.n,signed:r.terminal.length,private:x,congruence:q});}terminal.sort((a,b)=>a.n-b.n);for(const n of [1035,1105,2048]){const o=n===2048?JSON.parse(fs.readFileSync(path.join(worker,'geometry','borel-census','2048-exact-four-coordinate-upper-layers.json'))):readEnvelope(path.join(base,'upper-'+n+'.json'))[0],first=o.first??o.j,lev=n===2048?o.upper:o.rank.slice(first).map((_,i)=>o.selected.filter(v=>v[0]===first+i).map(v=>v.slice(1)));let sup=[];for(let i=lev.length-1;i>=0;i--){sup=sup.concat(lev[i]);upper.push({n,d:first+i,private:residualPlaneHall(n,lev[i],sup),congruence:congruenceOffPlane(n,lev[i],sup),controlled:fixedPlanarResidual(n,first+i,lev[i],sup)});}}return {sourceCommit:'3f56b27ddab76cd9114fd0502a3f85b4b1954d9c',terminal,upper};}
if(require.main===module)console.log(JSON.stringify(compare(process.argv[2]??path.resolve(__dirname,'..'))));
module.exports={residualPlaneHall,congruenceOffPlane,fixedPlanarResidual,compare};
