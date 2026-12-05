// Integer certificate for any upper cutoff with no local horizontal contacts; true even radii and parity-rounded odd covers.
'use strict';
const CAP=1;
function cyclicPotential(q,p,terminalOnly){
 const nstate=400,INF=10000,flag=(a,b)=>a===2&&b!==1?4:a,dec=u=>u===4?2:u,enc=(a,b,u,v)=>((a*4+b)*5+u)*5+v;
 function ok(a,b,u,v){const q=[b,dec(u),dec(v)];
 if(a===0)return !q.includes(2)&&!q.includes(3);
 if(a===1)return !q.includes(1)&&q.includes(0)&&q.includes(2)&&!q.includes(3)&&!(u===4&&v===4);
 if(a===2)return !q.includes(2)&&q.includes(1)&&!q.includes(0);
 return q.every(z=>z>=2);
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
 const z=(a,b,x,y)=>((4*a+b)*5+x)*5+y,val=a=>a===1?1:a===2?-1:0,v=a=>a===4?2:a;
 const allowed=terminal?[0,1,2,4]:[0,1,2,3,4];
 const ok=(a,b,t,u)=>{const n=[b,v(t),v(u)];return a===0?n.every(x=>x<2):a===1?!n.includes(1)&&n.includes(2)&&n.includes(0)&&!n.includes(3)&&!(t===4&&u===4):a===2?!n.includes(2)&&n.includes(1)&&!n.includes(0):n.every(x=>x>=2);};
 let high=-100;const cols=terminal?3:4;
 for(let a=0;a<cols;a++)for(let b=0;b<cols;b++)for(const u of allowed)for(const w of allowed)for(const x of allowed)for(const y of allowed){
 if(!ok(a,b,u,x)||!ok(b,a,w,y))continue;
 const bad=P[z(a,b,u,w)]+Math.max(P[z(a,b,x,y)],P[z(b,a,y,x)])-val(a)-val(b);high=Math.max(high,bad);}
 return high;
}

function globalMarkedSigned(p,q){const INF=10000,D0=[0,1,2,3],off=D0.map(i=>[i,i]),on=D0.flatMap(i=>D0.filter(j=>i>=2||j<2).map(j=>[i,j]));const enc=(a,b)=>5*a+b,dec=i=>[Math.floor(i/5),i%5],flag=(i,x)=>i===2&&!x.includes(1)?4:i,fl=(a,b)=>enc(flag(a[0],b),flag(a[1],b)),cv=x=>x===4?2:x,prime=[off,on];
const legal=(a,b,p,q)=>a.every((h,s)=>{const u=p[s],v=q[s],ns=[...b,cv(u),cv(v)];if(h===0)return ns.every(x=>x<2);if(h===1)return !ns.includes(1)&&ns.includes(0)&&ns.includes(2)&&!ns.includes(3)&&!(u===4&&v===4);if(h===2)return !ns.includes(2)&&ns.includes(1)&&!ns.includes(0);return ns.every(x=>x>=2);});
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

function deepEven(k){
 const d=k+2,flag=d+1,cs=Array.from({length:d+1},(_,i)=>i),fs=[...cs,flag],cv=x=>x===flag?2:x,
 fg=(x,m)=>x===2&&m!==1?flag:x, valid=(a,b)=>a===0?b<=1:b===0?a===1:Math.abs(a-b)===1||(a===d&&b===d);
 const ok=(a,b,u,v)=>{const ns=[b,cv(u),cv(v)];
 if(!ns.every(x=>valid(a,x)))return false;
 if(a===0)return true;if(a!==d&&!ns.includes(a-1))return false;
 if(a===1) return ns.includes(2)&&!(u===flag&&v===flag);
 return true;};
 const id=new Map,st=[],kid=[],label=(a,b,u,v)=>[a,b,u,v].join('/');const pairs=cs.flatMap(a=>cs.filter(b=>valid(a,b)).map(b=>[a,b]));
 for(const [a,b] of pairs)for(const u of fs)if(valid(a,cv(u)))for(const v of fs)if(valid(b,cv(v))){id.set(label(a,b,u,v),st.length);st.push([a,b,u,v]);kid.push([]);}
 for(let z=0;z<st.length;z++){const [a,b,u,v]=st[z];for(const [c,m] of pairs)if(ok(b,a,v,fg(c,m)))for(const [e,f] of pairs)if(ok(a,b,u,fg(f,e))&&valid(m,e)){
 const i=id.get(label(c,m,fg(b,a),fg(e,f))),j=id.get(label(e,f,fg(m,c),fg(a,b)));if(i===undefined||j===undefined)throw Error('missing');kid[z].push([i,j]);}}
 const M=st.length,INF=1e8,w=st.map(([a,b])=>+(a===1)+(b===1)-(a===2)-(b===2)),h=st.map(([a,b])=>+(a===2)+(b===2)),m=Array(M).fill(INF),hh=Array(M).fill(0),roots=st.flatMap(([a,b,u,v],z)=>!a&&!b&&u<2&&v<2?[z]:[]);roots.forEach(z=>m[z]=0);
 let iteration=0;for(;iteration<60;iteration++){let old=m.slice(),oh=hh.slice();for(let z=0;z<M;z++)for(const[i,j]of kid[z])if(old[i]<INF&&old[j]<INF){const n=w[z]+old[i]+old[j],nh=h[z]+oh[i]+oh[j];if(n<m[z]||n===m[z]&&nh<hh[z]){m[z]=n;hh[z]=nh;}}
 if(m.every((v,z)=>v===old[z])&&hh.every((v,z)=>v===oh[z]))break;if(m[roots[0]]<-1e7)break;}
 const root=m[roots[0]],eligible=st.flatMap((s,z)=>m[z]<INF?[z]:[]);
 const Q=eligible.slice(),vis=new Set(Q);for(let x=0;x<Q.length;x++)for(const [i,j] of kid[Q[x]])if(m[i]<INF&&m[j]<INF)for(const v of [i,j])if(!vis.has(v)){Q.push(v);vis.add(v);}
 const tight=(z,i,j)=>m[z]===w[z]+m[i]+m[j];
 const reach=Array.from({length:M},()=>new Uint8Array(M));
 for(const z of Q){reach[z][z]=1;for(const [i,j] of kid[z])if(tight(z,i,j))reach[z][i]=reach[z][j]=1;}
 for(const z of Q)for(const i of Q)if(reach[i][z])for(const j of Q)if(reach[z][j])reach[i][j]=1;
 let groups=[],map=Array(M).fill(-1),seen=new Set;for(const z of Q){if(seen.has(z))continue;const g=Q.filter(i=>reach[z][i]&&reach[i][z]);g.forEach(i=>seen.add(i));if(g.some(a=>kid[a].some(([i,j])=>tight(a,i,j)&&((g.includes(i)&&h[a]+hh[j]>0)||(g.includes(j)&&h[a]+hh[i]>0))))){const ix=groups.length;groups.push(g);g.forEach(i=>map[i]=ix);}}
 let reg=0,branch=0,cap=new Set,minown=10,sees=false;for(const z of Q)for(const [i,j] of kid[z])if(tight(z,i,j)&&map[z]>=0){const l=map[i]===map[z],r=map[j]===map[z];if(l||r){reg++;branch+=+(l&&r);minown=Math.min(minown,h[z]);const b=l?j:i;cap.add(b);if(groups.flat().some(c=>reach[b][c]))sees=true;}}
 const caps=[];for(const mode of ['F','start','face']){let B=Array(M).fill(0),it=0;for(;it<75;it++){const b=B.slice();for(const z of Q)for(const [i,j]of kid[z])if(tight(z,i,j)){
 let l=map[z]>=0&&map[z]===map[i],r=map[z]>=0&&map[z]===map[j],v=l?b[i]:r?b[j]:b[i]+b[j]+(mode==='F'?h[z]:mode==='start'?+(map[i]>=0)+(map[j]>=0):+(!!(st[z][0]||st[z][1])));B[z]=Math.max(v,B[z]);}
 if(B.every((v,z)=>v===b[z]))break;}
 caps.push([mode,Math.max(...B),it,Math.max(0,...[...cap].map(z=>B[z]))]);}
 if(M!==49||eligible.length!==49||kid.some(rs=>!rs.length))throw Error("incomplete admissible-state closure");
 if(roots.some(z=>m[z]!==0)||Math.min(...m)!==0||Math.max(...m)!==2)throw Error("finite-completion values");
 for(let z=0;z<M;z++)for(const[i,j]of kid[z])if(m[z]>w[z]+m[i]+m[j])throw Error("Bellman violation");
 const patterns=groups.map(g=>g.map(z=>st[z]));let expected=[[[2,3,1,4]],[[2,3,3,2]],[[3,2,2,3]],[[3,2,4,1]]];
 if(JSON.stringify(patterns)!==JSON.stringify(expected)||reg!==4||branch||minown!==1||cap.size!==2||sees)throw Error("spine transition");
 if(JSON.stringify(caps)!==JSON.stringify([['F',14,6,1],['start',3,4,0],['face',23,7,2]]))throw Error("pruning or cap bound");
 return {allStates:M,roots,minRange:[0,2],classes:patterns,capStates:[...cap].map(z=>st[z]),reg,branch,minown,caps};
}
const c=cyclicPotential(1,0,false),t=positivePotential(1,0,false),s=globalMarkedSigned(0,1),loss=joinLoss(c.vals,false);
if(c.root!==0||c.it!==0||t.root!==2||t.it!==4||loss!==3)throw Error("projective forest/cut");
if(s.off!==4||s.marked!==3||s.it!==4)throw Error("two-sheet axis");
console.log(JSON.stringify({projectiveTree:t.root,cutLoss:loss,signedTree:s,stability:deepEven(1)},null,2));
