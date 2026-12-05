// Terminal contour stability. Run with node terminal_strip_stability.js.
// State encoding and exterior rules match unbounded_contour_potential.js.
'use strict';
function verifyTerminalGrammar(){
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
const tq=queue.map(z=>G[z].filter(tight));const reach=Array.from({length:nstate},()=>new Uint8Array(nstate));
 for(const z of queue){reach[z][z]=1;for(const e of G[z].filter(tight))reach[z][e.next]=1;}
 for(const k of queue)for(const i of queue)if(reach[i][k])for(const j of queue)if(reach[k][j])reach[i][j]=1;
 const cl=[],done=new Set;for(const z of queue){if(done.has(z))continue;const A=queue.filter(x=>reach[z][x]&&reach[x][z]);A.forEach(x=>done.add(x));
 const nontriv=A.some(x=>G[x].some(e=>tight(e)&&A.includes(e.next)&&e.h>0));if(nontriv){const E=A.flatMap(x=>G[x].filter(e=>tight(e)&&A.includes(e.next)));const set=new Set(A),branch=E.filter(e=>set.has(e.sib)).length;cl.push({states:A,edges:E.length,branch,hs:[...new Set(E.map(e=>e.h))]});}}

const index=new Map;cl.forEach((c,k)=>c.states.forEach(z=>index.set(z,k)));
const regular=(z,i,j)=>index.has(z)&&(index.get(i)===index.get(z)||index.get(j)===index.get(z));
const reports={};for (const label of ["outHigh","pathStart","allHigh","markedFaces"]){
 const v=Array(nstate).fill(0);let passes=0,hold=false;
 for(;passes<100;passes++){const before=v.slice();for(const z of queue){const ab=Math.floor(z/25),h=+(ab>>2===2)+ +(ab%4===2);for(let t=0;t<R[z].length;t++){const [i,j]=R[z][t];if(min[z]!==4*(w(ab>>2)+w(ab%4))+h+min[i]+min[j])continue;
 if(label==="allHigh" && (index.has(z)||[...index.keys()].some(x=>reach[z][x])))continue;
 let value=0;if(regular(z,i,j)){const next=index.get(i)===index.get(z)?i:j;value=before[next];}
 else{const starts= +index.has(i)+ +index.has(j);value=before[i]+before[j]+(label==="pathStart"?starts:label==="markedFaces"?+(ab!==0):h);}
 v[z]=Math.max(v[z],value);
 }}if(v.every((x,k)=>x===before[k])){hold=true;break;}}
 reports[label]={max:Math.max(...queue.map(x=>v[x])),passes,hold,root:v[0],bySib:[6,256,264,272].map(z=>v[z])};
}
if (R.filter(r=>r.length).length!==77 || min.filter(x=>x<INF).length!==77 || queue.length!==62 || ![0,1,5,6].every(z=>queue.includes(z))) throw Error("state coverage");
for(let z=0;z<nstate;z++){
  if((R[z].length>0)!==(min[z]<INF)) throw Error("non-completable state");
  let ab=Math.floor(z/25),a=ab>>2,b=ab%4,wt=4*(w(a)+w(b))+(a===2)+(b===2);
  for(const [i,j] of R[z]) if(min[z]>wt+min[i]+min[j]) throw Error("Bellman inequality");
}
if (Math.min(...min)!==-2 || Math.max(...min.filter(x=>x<INF))!==10) throw Error("cost range");
if (cl.length!==2 || cl.some(c=>c.states.length!==4||c.edges!==5||c.branch!==0)) throw Error("productive classes");
for(const [label,cap] of Object.entries({outHigh:8,pathStart:2,allHigh:6,markedFaces:10})) {
 if(!reports[label].hold || reports[label].max!==cap) throw Error("uncertified majorant "+label);
}
const es=cl.flatMap(c=>c.states.flatMap(z=>[...new Set(G[z].filter(e=>tight(e)&&c.states.includes(e.next)).map(e=>e.t))].map(t=>({z,t,kids:R[z][t],h:+(Math.floor(z/25)>>2===2)+ +(Math.floor(z/25)%4===2)}))));
for(const {z,kids,h} of es){
 if(h<1) throw Error("spine has no high");
 const side=kids.find(v=>index.get(v)!==index.get(z));
 if (![6,256,264,272].includes(side) || [...index.keys()].some(c=>reach[side][c])) throw Error("side can enter productive class");
}
if(JSON.stringify(reports.markedFaces.bySib)!=="[0,7,3,3]") throw Error("cap diameter");
return {eligible:77,reachable:62,classes:cl,majorants:reports,regularProductions:es};
}
console.log(JSON.stringify(verifyTerminalGrammar(),null,2));
