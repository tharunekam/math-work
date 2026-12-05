#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
function cyclicPotential(q,p,terminalOnly){
 const nstate=400,INF=10000,flag=(a,b)=>a===2&&b!==1?4:a,dec=u=>u===4?2:u,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 function ok(a,b,u,v){const q=[b,dec(u),dec(v)];
 if(a===0)return !q.includes(2)&&!q.includes(3);
 if(a===1)return q.includes(0)&&q.includes(2)&&!q.includes(3)&&!(u===4&&v===4);
 if(a===2)return q.includes(1)&&!q.includes(0);
 return q.every(z=>z>=2);
 }
 const R=Array.from({length:nstate},()=>[]);
 const w=c=>c===1?1:c===2?-1:0;
 for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let u=0;u<5;u++)for(let v=0;v<5;v++){
 const z=enc(a,b,u,v);for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 if(terminalOnly&&[a,b,c,d,e,f].includes(3))continue;
 if(!ok(a,b,u,flag(f,e))||!ok(b,a,v,flag(c,d)))continue;
 R[z].push([enc(c,d,flag(b,a),flag(e,f)),enc(e,f,flag(d,c),flag(a,b))]);}}
let tab=new Int32Array(nstate).fill(6);for(const u of [0,1])for(const v of [0,1])tab[enc(0,0,u,v)]=0;
 const seq=[];for(let it=0;it<35;it++){const E=new Int32Array(nstate).fill(INF);for(let z=0;z<nstate;z++){
 const k=Math.floor(z/25),a=k>>2,b=k%4,ww=q*(w(a)+w(b))+p*((a>=2)+(b>=2));for(const [i,j]of R[z])if(true)E[z]=Math.min(E[z],tab[i]+tab[j]+ww);}
 let diff=0;for(let z=0;z<nstate;z++){E[z]=Math.min(E[z],tab[z]);if(E[z]!==tab[z])diff++;}seq.push(E[0]);tab=E;if(!diff)return {it,vals:[...tab],root:tab[0]};if(tab[0]<-20000)break;}
 return {seq,root:tab[0]};}
function positivePotential(q,p,terminalOnly){
 const nstate=400,INF=10000,flag=(a,b)=>a===2&&b!==1?4:a,dec=u=>u===4?2:u,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 function ok(a,b,u,v){const q=[b,dec(u),dec(v)];
 if(a===0)return !q.includes(2)&&!q.includes(3);
 if(a===1)return q.includes(0)&&q.includes(2)&&!q.includes(3)&&!(u===4&&v===4);
 if(a===2)return q.includes(1)&&!q.includes(0);
 return q.every(z=>z>=2);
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
 const z=(a,b,x,y)=>((4*a+b)*5+x)*5+y,val=a=>a===1?4:a===2?-3:a===3?1:0,v=a=>a===4?2:a;
 const allowed=terminal?[0,1,2,4]:[0,1,2,3,4];
 const ok=(a,b,t,u)=>{const n=[b,v(t),v(u)];return a===0?n.every(x=>x<2):a===1?n.includes(2)&&n.includes(0)&&!n.includes(3)&&!(t===4&&u===4):a===2?n.includes(1)&&!n.includes(0):n.every(x=>x>=2);};
 let high=-100;const cols=terminal?3:4;
 for(let a=0;a<cols;a++)for(let b=0;b<cols;b++)for(const u of allowed)for(const w of allowed)for(const x of allowed)for(const y of allowed){
 if(!ok(a,b,u,x)||!ok(b,a,w,y))continue;
 const bad=P[z(a,b,u,w)]+Math.max(P[z(a,b,x,y)],P[z(b,a,y,x)])-val(a)-val(b);high=Math.max(high,bad);}
 return high;
}
for(const terminal of [true,false]){
 const c=cyclicPotential(4,1,terminal),p=positivePotential(4,1,terminal),loss=joinLoss(c.vals,terminal);
 assert.equal(c.root,0);assert.equal(c.it,4);assert.equal(Math.min(...c.vals),-2);assert.equal(Math.max(...c.vals),6);assert.equal(loss,terminal?8:10);assert.equal(p.it,5);assert.equal(p.root,6);
 console.log(JSON.stringify({terminal,cyclicIterations:c.it,cyclicPotential:c.vals,nonemptyTreeMinimum:p.root,cutEdgeLoss:loss}));}

function findPump(){
 const q=4,p=1,terminalOnly=true;const nstate=400,INF=10000,flag=(a,b)=>a===2&&b!==1?4:a,dec=u=>u===4?2:u,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 function ok(a,b,u,v){const q=[b,dec(u),dec(v)];
 if(a===0)return !q.includes(2)&&!q.includes(3);
 if(a===1)return q.includes(0)&&q.includes(2)&&!q.includes(3)&&!(u===4&&v===4);
 if(a===2)return q.includes(1)&&!q.includes(0);
 return q.every(z=>z>=2);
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
 let rounds=0;for(;rounds<12;rounds++){const old=min.slice(),os=H.slice();for(let z=0;z<nstate;z++){const pair=Math.floor(z/25),a=pair>>2,b=pair%4,h=(a===2)+(b===2),wgt=4*(w(a)+w(b))+h;
 for(let t=0;t<R[z].length;t++){const [i,j]=R[z][t];if(old[i]===INF||old[j]===INF)continue;
 const c=wgt+old[i]+old[j],hh=h+os[i]+os[j];if(c<min[z]||c===min[z]&&hh<H[z]){min[z]=c;H[z]=hh;S[z]=t;}}}}
 const G=R.map((rs,z)=>{const pair=Math.floor(z/25),a=pair>>2,b=pair%4,h=(a===2)+(b===2),wgt=4*(w(a)+w(b))+h,ls=[];if(min[z]===INF)return ls;
 for(let t=0;t<rs.length;t++){const [i,j]=rs[t];if(min[i]===INF||min[j]===INF)continue;for(const [next,sib]of [[i,j],[j,i]])ls.push({z,next,sib,h:h+H[sib],w:wgt+min[sib],t});}return ls;});
 const fromRoot=new Map([[0,[]]]),queue=[0];for(let i=0;i<queue.length;i++){const z=queue[i];for(const e of G[z])if(!fromRoot.has(e.next)){fromRoot.set(e.next,[...fromRoot.get(z),e]);queue.push(e.next);}}
 const tight=e=>min[e.z]===e.w+min[e.next];
 let best=null;for(const root of queue){const Q=[[root,[],0]],seen=new Set;for(let j=0;j<Q.length;j++){const [z,path,h]=Q[j];if(path.length>6||h>8)continue;for(const e of G[z].filter(tight)){
 const nh=h+e.h,ee=[...path,e];if(e.next===root&&nh>0){if(!best||nh<best.h||nh===best.h&&ee.length<best.cycle.length)best={root,h:nh,entry:fromRoot.get(root),cycle:ee,base:[min[root],H[root]]};continue;}const k=[e.next,nh].join('/');if(!seen.has(k)){seen.add(k);Q.push([e.next,ee,nh]);}}}}
 return best;
}
const pump=findPump();assert.equal(pump.root,152);assert.deepEqual(pump.base,[4,8]);assert.deepEqual(pump.cycle.map(e=>[e.z,e.next,e.sib,e.h,e.w]),[[152,239,256,7,-1],[239,152,6,1,1]]);assert.deepEqual(pump.entry.map(e=>[e.z,e.next,e.sib,e.h,e.w]),[[0,152,235,8,4]]);console.log(JSON.stringify({pump}));
function globalMarkedSigned(p,q){const INF=10000,D0=[0,1,2,3],off=D0.map(i=>[i,i]),on=D0.flatMap(i=>D0.filter(j=>i>=2||j<2).map(j=>[i,j]));const enc=(a,b)=>5*a+b,dec=i=>[Math.floor(i/5),i%5],flag=(i,x)=>i===2&&!x.includes(1)?4:i,fl=(a,b)=>enc(flag(a[0],b),flag(a[1],b)),cv=x=>x===4?2:x,prime=[off,on];
const legal=(a,b,p,q)=>a.every((h,s)=>{const u=p[s],v=q[s],ns=[...b,cv(u),cv(v)];if(h===0)return ns.every(x=>x<2);if(h===1)return ns.includes(0)&&ns.includes(2)&&!ns.includes(3)&&!(u===4&&v===4);if(h===2)return ns.includes(1)&&!ns.includes(0);return ns.every(x=>x>=2);});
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
const sx=globalMarkedSigned(1,4);assert.deepEqual(sx,{off:12,marked:12,it:5});console.log(JSON.stringify({signedMarked:sx}));
