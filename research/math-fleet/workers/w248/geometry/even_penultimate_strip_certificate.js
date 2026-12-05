// Exact even penultimate terminal geometry. Run with Node.js.
'use strict';
const CAP=1;
function cyclicPotential(q,p,terminalOnly){
 const nstate=400,INF=10000,flag=(a,b)=>a===2&&b!==1?4:a,dec=u=>u===4?2:u,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 function ok(a,b,u,v){const q=[b,dec(u),dec(v)];
 if(a===0)return !q.includes(2)&&!q.includes(3);
 if(a===1)return !q.includes(1)&&q.includes(0)&&q.includes(2)&&!q.includes(3)&&!(u===4&&v===4);
 if(a===2)return !q.includes(2)&&q.includes(1)&&!q.includes(0);
 return q.every(z=>z===2);
 }
 const R=Array.from({length:nstate},()=>[]);
 const w=c=>c===1?1:c===2?-1:0;
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let u=0;u<5;u++)for(let v=0;v<5;v++){
 const z=enc(a,b,u,v);for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 if(terminalOnly&&[a,b,c,d,e,f].includes(3))continue;
 if(!ok(a,b,u,flag(f,e))||!ok(b,a,v,flag(c,d)))continue;
 R[z].push([enc(c,d,flag(b,a),flag(e,f)),enc(e,f,flag(d,c),flag(a,b))]);}}
let tab=new Int32Array(nstate).fill(CAP);for(const u of [0,1])for(const v of [0,1])tab[enc(0,0,u,v)]=0;
 const seq=[];for(let it=0;it<35;it++){const E=new Int32Array(nstate).fill(INF);for(let z=0;z<nstate;z++){
 const k=Math.floor(z/25),a=k>>2,b=k%4,ww=q*(w(a)+w(b))+p*((a>=2)+(b>=2));for(const [i,j]of R[z])if(true)E[z]=Math.min(E[z],tab[i]+tab[j]+ww);}
 let diff=0;for(let z=0;z<nstate;z++){E[z]=Math.min(E[z],tab[z]);if(E[z]!==tab[z])diff++;}seq.push(E[0]);tab=E;if(!diff)return {it,vals:[...tab],root:tab[0]};if(tab[0]<-20000)break;}
 return {seq,root:tab[0]};}
function positivePotential(q,p,terminalOnly){
 const nstate=400,INF=10000,flag=(a,b)=>a===2&&b!==1?4:a,dec=u=>u===4?2:u,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 function ok(a,b,u,v){const q=[b,dec(u),dec(v)];
 if(a===0)return !q.includes(2)&&!q.includes(3);
 if(a===1)return !q.includes(1)&&q.includes(0)&&q.includes(2)&&!q.includes(3)&&!(u===4&&v===4);
 if(a===2)return !q.includes(2)&&q.includes(1)&&!q.includes(0);
 return q.every(z=>z===2);
 }
 const R=Array.from({length:nstate},()=>[]);
 const w=c=>c===1?1:c===2?-1:0;
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let u=0;u<5;u++)for(let v=0;v<5;v++){
 const z=enc(a,b,u,v);for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 if(terminalOnly&&[a,b,c,d,e,f].includes(3))continue;
 if(!ok(a,b,u,flag(f,e))||!ok(b,a,v,flag(c,d)))continue;
 R[z].push([enc(c,d,flag(b,a),flag(e,f)),enc(e,f,flag(d,c),flag(a,b))]);}}
let tab=new Int32Array(nstate*2).fill(INF);for(const u of [0,1])for(const v of [0,1])tab[2*enc(0,0,u,v)]=0;
 const seq=[];for(let it=0;it<35;it++){const E=new Int32Array(nstate*2).fill(INF);for(let z=0;z<nstate;z++){
 const k=Math.floor(z/25),a=k>>2,b=k%4,ww=q*(w(a)+w(b))+p*((a>=2)+(b>=2));for(const [i,j]of R[z])for(const l of [0,1])for(const r of [0,1])if(tab[2*i+l]<INF&&tab[2*j+r]<INF){const pos=+(a>=2||b>=2||l||r),ind=2*z+pos;E[ind]=Math.min(E[ind],tab[2*i+l]+tab[2*j+r]+ww);}}
 let diff=0;for(let z=0;z<2*nstate;z++)if(E[z]!==tab[z])diff++;seq.push(E[0]);tab=E;if(!diff)return {it,vals:[...tab],root:tab[1]};if(tab[0]<-20000)break;}
 return {seq,root:tab[0]};}
function joinLoss(P,terminal){
 const z=(a,b,x,y)=>((4*a+b)*5+x)*5+y,val=a=>a===1?1:a===2?-1:0,v=a=>a===4?2:a;
 const allowed=terminal?[0,1,2,4]:[0,1,2,3,4];
 const ok=(a,b,t,u)=>{const n=[b,v(t),v(u)];return a===0?n.every(x=>x<2):a===1?!n.includes(1)&&n.includes(2)&&n.includes(0)&&!n.includes(3)&&!(t===4&&u===4):a===2?!n.includes(2)&&n.includes(1)&&!n.includes(0):n.every(x=>x===2);};
 let high=-100;const cols=terminal?3:4;
 for(let a=0;a<cols;a++)for(let b=0;b<cols;b++)for(const u of allowed)for(const w of allowed)for(const x of allowed)for(const y of allowed){
 if(!ok(a,b,u,x)||!ok(b,a,w,y))continue;
 const bad=P[z(a,b,u,w)]+Math.max(P[z(a,b,x,y)],P[z(b,a,y,x)])-val(a)-val(b);high=Math.max(high,bad);}
 return high;
}

function findPump(){
 const q=1,p=0,terminalOnly=false;const nstate=400,INF=10000,flag=(a,b)=>a===2&&b!==1?4:a,dec=u=>u===4?2:u,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 function ok(a,b,u,v){const q=[b,dec(u),dec(v)];
 if(a===0)return !q.includes(2)&&!q.includes(3);
 if(a===1)return !q.includes(1)&&q.includes(0)&&q.includes(2)&&!q.includes(3)&&!(u===4&&v===4);
 if(a===2)return !q.includes(2)&&q.includes(1)&&!q.includes(0);
 return q.every(z=>z===2);
 }
 const R=Array.from({length:nstate},()=>[]);
 const w=c=>c===1?1:c===2?-1:0;
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let u=0;u<5;u++)for(let v=0;v<5;v++){
 const z=enc(a,b,u,v);for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 if(terminalOnly&&[a,b,c,d,e,f].includes(3))continue;
 if(!ok(a,b,u,flag(f,e))||!ok(b,a,v,flag(c,d)))continue;
 R[z].push([enc(c,d,flag(b,a),flag(e,f)),enc(e,f,flag(d,c),flag(a,b))]);}}
const min=Array(nstate).fill(INF),H=Array(nstate).fill(0),S=Array(nstate).fill(-1);
 for(const u of [0,1])for(const v of [0,1]){const z=enc(0,0,u,v);min[z]=0;S[z]=-2;}
 let rounds=0;for(;rounds<12;rounds++){const old=min.slice(),os=H.slice();for(let z=0;z<nstate;z++){const pair=Math.floor(z/25),a=pair>>2,b=pair%4,h=(a===2)+(b===2),wgt=w(a)+w(b);
 for(let t=0;t<R[z].length;t++){const [i,j]=R[z][t];if(old[i]===INF||old[j]===INF)continue;
 const c=wgt+old[i]+old[j],hh=h+os[i]+os[j];if(c<min[z]||c===min[z]&&hh<H[z]){min[z]=c;H[z]=hh;S[z]=t;}}}}
 const G=R.map((rs,z)=>{const pair=Math.floor(z/25),a=pair>>2,b=pair%4,h=(a===2)+(b===2),wgt=w(a)+w(b),ls=[];if(min[z]===INF)return ls;
 for(let t=0;t<rs.length;t++){const [i,j]=rs[t];if(min[i]===INF||min[j]===INF)continue;for(const [next,sib]of [[i,j],[j,i]])ls.push({z,next,sib,h:h+H[sib],w:wgt+min[sib],t});}return ls;});
 const fromRoot=new Map([[0,[]]]),queue=[0];for(let i=0;i<queue.length;i++){const z=queue[i];for(const e of G[z])if(!fromRoot.has(e.next)){fromRoot.set(e.next,[...fromRoot.get(z),e]);queue.push(e.next);}}
 const tight=e=>min[e.z]===e.w+min[e.next];
const tq=queue.map(z=>G[z].filter(tight));const reach=Array.from({length:nstate},()=>new Uint8Array(nstate));
 for(const z of queue){reach[z][z]=1;for(const e of G[z].filter(tight))reach[z][e.next]=1;}
 for(const k of queue)for(const i of queue)if(reach[i][k])for(const j of queue)if(reach[k][j])reach[i][j]=1;
 const cl=[],done=new Set;for(const z of queue){if(done.has(z))continue;const A=queue.filter(x=>reach[z][x]&&reach[x][z]);A.forEach(x=>done.add(x));
 const nontriv=A.some(x=>G[x].some(e=>tight(e)&&A.includes(e.next)&&e.h>0));if(nontriv){const E=A.flatMap(x=>G[x].filter(e=>tight(e)&&A.includes(e.next)));const set=new Set(A),branch=E.filter(e=>set.has(e.sib)).length;cl.push({states:A,edges:E.length,branch,hs:[...new Set(E.map(e=>e.h))]});}}

const index=new Map;cl.forEach((c,k)=>c.states.forEach(z=>index.set(z,k)));
const regular=(z,i,j)=>index.has(z)&&(index.get(i)===index.get(z)||index.get(j)===index.get(z));
const reports={};for (const label of ["outHigh","pathStart","allHigh","markedFaces"]){
 const v=Array(nstate).fill(0);let passes=0,hold=false;
 for(;passes<100;passes++){const before=v.slice();for(const z of queue){const ab=Math.floor(z/25),h=+(ab>>2===2)+ +(ab%4===2);for(let t=0;t<R[z].length;t++){const [i,j]=R[z][t];if(min[z]!==w(ab>>2)+w(ab%4)+min[i]+min[j])continue;
 if(label==="allHigh" && (index.has(z)||[...index.keys()].some(x=>reach[z][x])))continue;
 let value=0;if(regular(z,i,j)){const next=index.get(i)===index.get(z)?i:j;value=before[next];}
 else{const starts= +index.has(i)+ +index.has(j);value=before[i]+before[j]+(label==="pathStart"?starts:label==="markedFaces"?+(ab!==0):h);}
 v[z]=Math.max(v[z],value);
 }}if(v.every((x,k)=>x===before[k])){hold=true;break;}}
 reports[label]={max:Math.max(...queue.map(x=>v[x])),passes,hold,root:v[0],bySib:[173,244].map(z=>v[z])};
}
const es=cl.flatMap(c=>c.states.flatMap(z=>[...new Set(G[z].filter(e=>tight(e)&&c.states.includes(e.next)).map(e=>e.t))].map(t=>({z,t,kids:R[z][t],h:+(Math.floor(z/25)>>2===2)+ +(Math.floor(z/25)%4===2)}))));
const ar=cl.map(c=>c.states.join(",")).sort().join("/");if(ar!=="284/292/363/371"||es.length!==4||es.some(e=>e.h!==1))throw Error("regular transitions");
if (R.filter(r=>r.length).length!==36 || min.filter(x=>x<INF).length!==36 || queue.length!==34 || ![0,1,5,6].every(z=>queue.includes(z)))throw Error("state coverage");
for(let z=0;z<nstate;z++){if((R[z].length>0)!==(min[z]<INF))throw Error("missing completion");let ab=Math.floor(z/25);for(const [i,j] of R[z])if(min[z]>w(ab>>2)+w(ab%4)+min[i]+min[j])throw Error("potential");}
if(Math.min(...min)!==0||Math.max(...min.filter(x=>x<INF))!==2)throw Error("potential range");
for (const [k,m] of Object.entries({outHigh:13,pathStart:3,allHigh:1,markedFaces:20}))if(!reports[k].hold||reports[k].max!==m)throw Error("reduced majorant "+k);
for(const e of es){const side=e.kids.find(z=>z!==e.z);if(![244,173].includes(side)||[...index.keys()].some(c=>reach[side][c]))throw Error("side cap");}
if(reports.markedFaces.bySib.some(x=>x!==2))throw Error("cap diameter");return {reachable:34,finite:36,cl,reports,es};}
function globalMarkedSigned(p,q){const INF=10000,D0=[0,1,2,3],off=D0.map(i=>[i,i]),on=D0.flatMap(i=>D0.filter(j=>i>=2||j<2).map(j=>[i,j]));const enc=(a,b)=>5*a+b,dec=i=>[Math.floor(i/5),i%5],flag=(i,x)=>i===2&&!x.includes(1)?4:i,fl=(a,b)=>enc(flag(a[0],b),flag(a[1],b)),cv=x=>x===4?2:x,prime=[off,on];
const legal=(a,b,p,q)=>a.every((h,s)=>{const u=p[s],v=q[s],ns=[...b,cv(u),cv(v)];if(h===0)return ns.every(x=>x<2);if(h===1)return !ns.includes(1)&&ns.includes(0)&&ns.includes(2)&&!ns.includes(3)&&!(u===4&&v===4);if(h===2)return !ns.includes(2)&&ns.includes(1)&&!ns.includes(0);return ns.every(x=>x===2);});
const kws=(t,a,b,x,y)=>[t,enc(...a),enc(...b),x,y].join('/'),id=new Map,states=[],table=[[],[]];
for(let t=0;t<2;t++)table[t]=[...new Set(prime[t].flatMap(z=>on.map(b=>fl(z,b))))];
for(let t=0;t<3;t++){const sa=+(t===1),sb=+(t===2);for(const a of prime[sa])for(const b of prime[sb])for(const x of table[sa])for(const y of table[sb]){id.set(kws(t,a,b,x,y),states.length);states.push([t,a,b,x,y]);}}
const R=states.map(()=>[]),hs=states.map(([,a,b])=>[...a,...b].filter(x=>x>=2).length),wc=states.map(([,a,b])=>[...a,...b].reduce((s,x)=>s+(x===1?1:x===2?-1:0),0));
for(let z=0;z<states.length;z++){const[t,a,b,x,y]=states[z],sa=+(t===1),sb=+(t===2),ux=dec(x),uy=dec(y);
 for(const f of prime[sa])for(const e of off){if(!legal(a,b,ux,dec(fl(f,e))))continue;
 for(const c of prime[sb])for(const d of off){if(!legal(b,a,uy,dec(fl(c,d))))continue;
 const l=id.get(kws(t===2?1:0,c,d,fl(b,a),fl(e,f))),r=id.get(kws(t===1?2:0,e,f,fl(d,c),fl(a,b)));if(l===undefined||r===undefined)throw Error('unknown child');R[z].push([l,r]);}}}
const make=()=>new Int32Array(states.length*2).fill(INF),Z=[0,0];let d=make();
for(let z=0;z<states.length;z++){const[t,a,b,x,y]=states[z];if(a.every(i=>!i)&&b.every(i=>!i)&&dec(x).every(i=>i<2)&&dec(y).every(i=>i<2))d[2*z]=0;}
for(let it=0;it<25;it++){const E=make();let changes=0;for(let z=0;z<states.length;z++){const val=p*hs[z]+q*wc[z];for(const [i,j]of R[z])for(const l of [0,1])for(const r of [0,1])if(d[2*i+l]<INF&&d[2*j+r]<INF){const x=2*z+(+(hs[z]>0||l||r));E[x]=Math.min(E[x],d[2*i+l]+d[2*j+r]+val);}}
for(let z=0;z<E.length;z++)if(E[z]!==d[z])changes++;d=E;const marked=d[2*id.get(kws(1,Z,Z,0,0))+1];
if(!changes)return{off:d[2*id.get(kws(0,Z,Z,0,0))+1],marked,it};if(marked < -10000)return {marked};}throw Error('did not converge');}

const cyclic=cyclicPotential(1,0,false),tree=positivePotential(1,0,false),cut=joinLoss(cyclic.vals,false),signed=globalMarkedSigned(0,1);
if(cyclic.root!==0||cyclic.it!==0||tree.root!==2||tree.it!==3||cut!==3)throw Error('finite/cut primary certificate');
if(signed.off!==4||signed.marked!==3||signed.it!==4)throw Error('signed axis');
console.log(JSON.stringify({finiteTreeMinimum:tree.root,cutLoss:cut,signed,strip:findPump()},null,2));
