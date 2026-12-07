import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const root=path.dirname(fileURLToPath(import.meta.url));
function archive(stem){
 const meta=JSON.parse(fs.readFileSync(path.join(root,stem+'.json'),'utf8'));
 const payload=execFileSync('xz',['-dc'],{input:Buffer.from(fs.readFileSync(path.join(root,stem+'.xz.b64'),'utf8'),'base64'),maxBuffer:16*1024*1024});
 let i=0,bag={};for(const row of meta){const b=payload.subarray(i,i+row.bytes);i+=b.length;
  if(b.length!==row.bytes||crypto.createHash('sha256').update(b).digest('hex')!==row.sha256)throw Error('corrupt input '+row.path);
  bag[row.path]=b.toString('utf8');}
 if(i!==payload.length)throw Error('archive suffix');return bag;
}
const eight=archive('eight-results'),initial=archive('heavy-results');
const parse=x=>x.trim().split('\n').map(s=>s.split(' ').map(Number));
const models=parse(eight['twelve-pair-sections.tsv']),domains=parse(eight['twelve-pivot-domains.tsv']),layouts=JSON.parse(initial['signed-subsystems.json']);
const old=initial['completed-heavy-duals.jsonl'].trim().split('\n').map(JSON.parse);
function source(index){let t=domains[index],m=models[t[0]],X=m.slice(2,20),Q=[...layouts[t[1]].blocks.map(q=>q.map(i=>X[i])),m.slice(20,24),m.slice(24,28)];return {X,Q,z:t[3],D:t.slice(6)};}

function geometry(d) {
 const N=3**d, sums=new Uint8Array(81*81), opposite=new Uint16Array(N), norm=new Uint16Array(N);
 for(let x=0;x<81;x++)for(let y=0;y<81;y++)sums[x*81+y]=(x%3+y%3)%3+3*sums[(x/3|0)*81+(y/3|0)];
 const add=(x,y)=>sums[(x%81)*81+y%81]+81*sums[(x/81|0)*81+(y/81|0)];
 for(let k=0;k<N;k++){opposite[k]=add(k,k);norm[k]=Math.min(k,opposite[k]);}
 function sec(a,b){return [norm[add(a,b)],norm[add(a,opposite[b])]];}
 function plane(q){let S=new Set(q);for(let i=0;i<4;i++)for(let j=0;j<i;j++)for(const v of sec(q[i],q[j]))S.add(v);if(S.size!==13)throw Error('nonquadrangle');return {q,ord:[...S].filter(p=>!q.includes(p))};}
 function fourth(a,b,c){let q=[];for(let bb of [b,opposite[b]])for(let cc of [c,opposite[c]])q.push(norm[add(add(a,bb),cc)]);return q;}
 return {N,norm,opposite,add,sec,plane,fourth};
}

function denseQuads(W,G){let S=new Set(W),ret=[];for(let i=0;i<W.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let u of G.fourth(W[i],W[j],W[k]))if(S.has(u)&&W.indexOf(u)>i)ret.push([W[k],W[j],W[i],u]);return ret;}

function smallSpan(arr,G){let p=[0];for(const v of arr){if(p.includes(v)||p.includes(G.opposite[v]))continue;let n=p.length;for(let j=0;j<n;j++){p.push(G.add(p[j],v),G.add(p[j],G.opposite[v]));}if(p.length>81)return null;}return p;}

function denseInput(X,Q,G){let heavy=[...new Set(Q.flatMap(q=>q.q).filter(y=>!X.includes(y)))],D=[...X.slice(0,5),...heavy],forbidden=new Uint8Array(G.N),baseImpossible=false;
 for(let i=0;i<D.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let x=0;x<k;x++)for(let y=0;y<x;y++){
 let span=smallSpan([D[i],D[j],D[k],D[x],D[y]],G);if(!span)continue;
 if(D.filter(v=>span.includes(v)).length>=6)baseImpossible=true;for(let ray of span)forbidden[G.norm[ray]]=1;}
 return {heavy,D,forbidden,baseImpossible};}

function denseReduce(X,oldQ,z,pool,G){
 const D0=denseInput(X,oldQ,G),old=[...new Set([...X,...oldQ.flatMap(q=>q.q)])],signed=new Set(old);
 function admit(y){if(y>0&&D0.forbidden[y])return -1;
 const D=y?[...D0.D,y]:D0.D,K=y?[...old,y]:old;
 const qs=[...oldQ];for(const q of denseQuads(D,G))if(!qs.some(o=>q.every(v=>o.q.includes(v))))qs.push(G.plane(q));
 const Kset=new Set([...K,z]),rho=new Set(K.flatMap(v=>G.sec(z,v))),ord=new Set();
 for(let i=0;i<qs.length;i++){let q=qs[i];if(q.ord.some(v=>ord.has(v)||Kset.has(v)||rho.has(v)))return -2;for(let v of q.ord)ord.add(v);
 for(let j=0;j<i;j++)if(q.q.filter(x=>qs[j].q.includes(x)).length>1)return -2;}
 let missing=0;for(let i=0;i<D.length;i++)for(let j=0;j<i;j++)if(!qs.some(q=>q.q.includes(D[i])&&q.q.includes(D[j]))&&G.sec(D[i],D[j]).some(v=>rho.has(v)||ord.has(v)))missing++;
 if(missing>2)return -3;return qs.length-oldQ.length;
 }
 if(D0.baseImpossible)return {reject:'solid',pool:[]};let test=admit(0);if(test<0)return {reject:test,pool:[]};
 let choices=[],counts={};for(let y of pool){let k=admit(y);counts[k]=(counts[k]||0)+1;if(k>=0)choices.push(y);}
 return {definitePlanes:test,counts,pool:choices};
}

function fullCut(weights,total) {
 const sorted=weights.slice().sort((a,b)=>a-b);let best=0,witness={r:0,side:'B',weights:[]};
 for(let r=0;r<=sorted.length;r++){
  let B=sorted.length-r,L=sorted.slice(0,r),toL=sorted.slice(r).reduce((s,w)=>s+Math.max(0,r-(total-1-9*w)),0)-3*L.reduce((s,w)=>s+w,0);
  let sc=w=>Math.max(0,B-(total-1-9*w))-3*w;let top=sorted.slice().sort((a,b)=>sc(b)-sc(a)||a-b).slice(0,r);
  let fromL=top.reduce((s,w)=>s+sc(w),0);
  if(toL>best){best=toL;witness={r,side:'B',weights:L};}
  if(fromL>best){best=fromL;witness={r,side:'L',weights:top};}
 }
 return {numerator:best,minimum_internal:Math.ceil(best/2),witness};
}

function hyperGeometry(G){const R=[];for(let n=1;n<G.N;n++)if(G.norm[n]===n)R.push(n);const inc=[];for(const h of R){let row=new Uint8Array(G.N),q=h,coeff=[];for(let j=0;j<7;j++){coeff.push(q%3);q=(q/3)|0;}for(let x=0;x<G.N;x++){let t=x,d=0;for(let j=0;j<7;j++){d+=coeff[j]*(t%3);t=(t/3)|0;}row[x]=Number(d%3===0);}inc.push(row);}return {R,inc};}

function hyperBounds(X,Q,z,D,G,HG,extra) {
 const K=[...X,...[...new Set(Q.flatMap(q=>q.q).filter(v=>!X.includes(v)))].sort((a,b)=>a-b)],weight=K.map((_,k)=>k<5?4:k<18?1:3),n=K.length,need=39-n;
 const planes=Q.map(p=>p.q.map(u=>K.indexOf(u))),ords=[...new Set(Q.flatMap(q=>q.ord))],incQ=K.map((_,j)=>planes.map((q,i)=>q.includes(j)?i:-1).filter(i=>i>=0));
 let rows=[],bounds=[],lo=[],hi=[];const cache=new Map();
 for(let h=0;h<HG.R.length;h++){let e=HG.inc[h],pin=e[z],inside=K.map(v=>e[v]),known=inside.reduce((a,b)=>a+b,0),baseWeight=inside.reduce((a,b,i)=>a+b*weight[i],0),counts=planes.map(q=>q.reduce((s,i)=>s+inside[i],0)),with4=counts.filter(a=>a===4).length;
 if(baseWeight%3||counts.includes(3))throw Error('invalid hyperplane source');
 const nMin=inside.map((_,j)=>incQ[j].filter(a=>counts[a]===4).length),lost=inside.map((_,j)=>incQ[j].filter(a=>counts[a]===1).length),localMax=nMin.slice(0,5).reduce((s,n)=>s+n,0);
 let maxExt=100;for(let j=0;j<n;j++)if(!inside[j])maxExt=Math.min(maxExt,38-9*weight[j]+6*weight[j]-incQ[j].reduce((s,k)=>s+Math.max(0,2-counts[k]),0));
 let pzMax=0;if(pin){let axes=new Set(ords.filter(o=>e[o]).map(o=>Math.min(o,...G.sec(o,z))));pzMax=Math.floor((84-axes.size)/3);}
 const mask=Uint8Array.from(D,v=>e[v]),cap=mask.reduce((s,v)=>s+v,0),a=inside.slice(0,5).reduce((s,v)=>s+v,0),l=inside.slice(5,18).reduce((s,v)=>s+v,0),k=known-a-l;
 let lower=need+1,upper=-1;
 for(let t=Math.max(0,need-D.length+cap);t<=Math.min(need,cap);t++){
  let N=known+t,total=(baseWeight+3*t)/3+4*pin-8,pm=pin*Math.max(0,Math.floor((N-35)/3)),other=Math.max(0,Math.floor((N-20)/2));
  if(N>maxExt||(t<need&&N>29)||baseWeight+3*t+12*pin>75||other>9||pm>pzMax)continue;
  let sum=0,mx=0,ok=true;for(let j=0;j<n;j++)if(inside[j]){let w=weight[j],bound=Math.max(nMin[j],Math.floor((N-1-(38-9*w)-3*w+lost[j]+1)/2));if(bound>3*w){ok=false;break;}sum+=bound;if(j<5)mx+=bound;}
  if(!ok)continue;
  let minN=Math.max(with4,Math.ceil((sum+t*other)/4),with4+mx-localMax,total-pzMax),maxN=Math.min(Math.floor(N*(N-1)/12),total-pm);
  if(extra){if(a+k+t>17)continue;const key=(a*16+l)*25+k+t;if(!cache.has(key))cache.set(key,fullCut([...Array(a).fill(4),...Array(l).fill(1),...Array(k+t).fill(3)],39).minimum_internal);
   minN=Math.max(minN,cache.get(key));}
  if(minN<=maxN){lower=Math.min(lower,t);upper=Math.max(upper,t);}
 }
 rows.push(mask);lo.push(lower);hi.push(upper);
 }return {rows,lo,hi,need,D};
}

class BasicLP { 
 constructor(A,b,c){this.m=b.length;this.n=c.length;const m=this.m,n=this.n;this.B=Array.from({length:m},(_,i)=>n+i);this.N=Array.from({length:n+1},(_,j)=>j===n?-1:j);this.D=Array.from({length:m+2},()=>new Float64Array(n+2));this.pivots=0;
 for(let i=0;i<m;i++){this.D[i].set(A[i]);this.D[i][n]=-1;this.D[i][n+1]=b[i];}for(let j=0;j<n;j++)this.D[m][j]=-c[j];this.D[m+1][n]=1;}
 pivot(r,s){const {D,m,n}=this,rr=D[r],inv=1/rr[s];for(let i=0;i<m+2;i++)if(i!==r){let a=D[i],p=a[s]*inv;if(p!==0){for(let j=0;j<n+2;j++)if(j!==s)a[j]-=rr[j]*p;a[s]=-p;}}
 for(let j=0;j<n+2;j++)if(j!==s)rr[j]*=inv;rr[s]=inv;[this.B[r],this.N[s]]=[this.N[s],this.B[r]];this.pivots++;}
 simplex(phase){const {D,m,n}=this,x=phase===1?m+1:m;for(let k=0;k<14000;k++){let s=-1;
 for(let j=0;j<=n;j++){if(phase===2&&this.N[j]===-1)continue;if(s===-1||D[x][j]<D[x][s]-1e-8||(Math.abs(D[x][j]-D[x][s])<1e-8&&this.N[j]<this.N[s]))s=j;}
 if(s<0||D[x][s]>=-1e-8)return true;
 let r=-1;for(let i=0;i<m;i++)if(D[i][s]>1e-8){let a=D[i][n+1]/D[i][s],b=r<0?0:D[r][n+1]/D[r][s];if(r===-1||a<b-1e-8||(Math.abs(a-b)<1e-8&&this.B[i]<this.B[r]))r=i;}
 if(r===-1)return false;this.pivot(r,s);
 }throw Error('numerical pivot ceiling');}
 solve(){const {D,m,n}=this;let r=0;for(let i=1;i<m;i++)if(D[i][n+1]<D[r][n+1])r=i;
 if(D[r][n+1]<-1e-8){this.pivot(r,n);if(!this.simplex(1)||D[m+1][n+1]<-1e-7)throw Error('unexpected infeasible slack problem');if(this.B.includes(-1)){r=this.B.indexOf(-1);let s=-1;for(let j=0;j<=n;j++)if(Math.abs(D[r][j])>1e-8&&(s<0||this.N[j]<this.N[s]))s=j;if(s>=0)this.pivot(r,s);}}
 if(!this.simplex(2))throw Error('unbounded slack');let x=new Float64Array(n),y=new Float64Array(m);for(let i=0;i<m;i++)if(this.B[i]>=0&&this.B[i]<n)x[this.B[i]]=D[i][n+1];for(let j=0;j<=n;j++)if(this.N[j]>=n)y[this.N[j]-n]=D[m][j];return {x,y,value:D[m][n+1],pivots:this.pivots};}
}

function splitSolve(M,limits={rounds:40}) {
 const R=M.rows.length,D=M.D.length,U=R*2+2+D,n=U+(M.extra?.length||0),need=M.need,empty=M.lo.findIndex((a,i)=>a>M.hi[i]);if(empty>=0)return {empty};
 const rhs=i=>i>=U?M.extra[i-U].cap:i<R?M.hi[i]:i<2*R?-M.lo[i-R]:i===2*R?need:i===2*R+1?-need:1;
 function dot(i,x){if(i>=U){let r=M.extra[i-U].values,s=0;for(let j=0;j<D;j++)if(r[j])s+=r[j]*x[j];return s;}if(i>=2*R+2)return x[i-2*R-2];if(i>=2*R){let z=0;for(let j=0;j<D;j++)z+=x[j];return i===2*R?z:-z;}
  let a=M.rows[i%R],v=0;for(let j=0;j<D;j++)if(a[j])v+=x[j];return i<R?v:-v;}
 function matrixRow(i){let a=new Float64Array(D+1);if(i>=U)a.set(M.extra[i-U].values);else if(i>=2*R+2)a[i-2*R-2]=1;else if(i>=2*R)a.fill(i===2*R?1:-1,0,D);else{const sign=i<R?1:-1;let c=M.rows[i%R];for(let j=0;j<D;j++)a[j]=c[j]*sign;}a[D]=-1;return a;}
 function choose(x,seen,k){let arr=[];for(let i=0;i<n;i++){if(seen.has(i))continue;let diff=dot(i,x)-rhs(i);
  if(diff>1e-7)arr.push([i,diff]);}arr.sort((a,b)=>b[1]-a[1]||a[0]-b[0]);return arr.slice(0,k).map(r=>r[0]);}
 let active=[2*R,2*R+1],seen=new Set(active),primal=new Float64Array(D).fill(need/D),total=0;
 for(let r=0;r<limits.rounds;r++){
  let added=choose(primal,seen,r===0?30:20);if(!added.length){if(!r)return {relaxationFeasible:true,...(limits.point?{point:[...primal]}:{}),round:r};return {relaxationFeasible:true,...(limits.point?{point:[...primal]}:{}),round:r,pivots:total};}
  for(let i of added){seen.add(i);active.push(i);}
  let A=active.map(matrixRow),c=new Float64Array(D+1);c[D]=-1;let lp=new BasicLP(A,active.map(rhs),c),v=lp.solve();total+=v.pivots;
  if(v.value< -1e-8){
   for(let scale of [100,1000,10000,100000,1000000,10000000,100000000]){
    let weights=Array.from(v.y,y=>Math.max(0,Math.round(y*scale))),cs=new Float64Array(D),right=0,cert=[];
    for(let k=0;k<weights.length;k++)if(weights[k]){let t=weights[k];right+=t*rhs(active[k]);cert.push([active[k]>=U?M.extra[active[k]-U].desc:active[k],t]);const a=A[k];for(let j=0;j<D;j++)cs[j]+=t*a[j];}
    const sum=[...cs].sort((a,b)=>a-b).slice(0,need).reduce((s,b)=>s+b,0);
    if(sum>right)return {rows:cert,rhs:right,selected_minimum:sum,round:r,pivots:total};
   }return {round:r,numericalOnly:v.value,pivots:total};
  }
  primal=v.x.subarray(0,D);
 }return {limited:true,pivots:total};
}

if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
const start=Number(process.argv[2]||0),end=Number(process.argv[3]||domains.length);
if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||start>=end||end>domains.length)throw Error('range');
const G=geometry(7),hg=hyperGeometry(G);
for(let index=start;index<end;index++){
 if('rows'in old[index]||'empty'in old[index])continue;
 const {X,Q,z,D}=source(index),planes=Q.map(q=>G.plane(q)),filtered=denseReduce(X,planes,z,D,G);
 const B=hyperBounds(X,planes,z,filtered.pool,G,hg,true);let v;
 try {v=splitSolve(B,{rounds:40});}catch(e){v={numericFailure:e.message};}
 console.log(JSON.stringify({index,source:domains[index][0],pivot:z,oldPool:D.length,newPool:filtered.pool.length,...v}));
}

}
export {source,domains,geometry,denseQuads,smallSpan,denseReduce,hyperGeometry,hyperBounds,splitSolve};
