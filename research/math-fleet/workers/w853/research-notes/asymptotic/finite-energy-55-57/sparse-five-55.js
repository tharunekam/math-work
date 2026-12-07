"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),{visit}=require("./exact-energy-path");
const arrays=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),intervals=JSON.parse(fs.readFileSync(process.argv[3],"utf8")),proof=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
const n=arrays.n,L=arrays.L;assert(n===55&&intervals.N===n&&intervals.L===L&&proof.n===n&&proof.L===L);
const inp=require("./inputs-58-60.json"),h=require("./lattice-small-high").lowerPanel(n,...arrays.spec,inp.records.find(v=>v.order===n),{onlyIngredients:true});
const c=require("./energy-costs-capacity").pricesForVariance(n,L),j=require("./energy-costs-joint").pricesForVariance(n,L);
const goal=BigInt(intervals.upper),m=require("./score-medium-55"),q=m.q,energy=q(L,n*n),shape=q(inp.mediumShape.minimumRawOverlap,1000000000);
function universalUpper(a){let z=0n;for(let i=1;i<n;i++){let v=0n;for(let k=1;k<n;k++)if((k-i)**2+Math.abs(k-i)<=L){const t=2n*a[i]*BigInt(k-i);if(t>v)v=t;}z+=v;}return Number((z+BigInt(L)-1n)/BigInt(L));}
const capBound=universalUpper(c.a),jointBound=universalUpper(j.a),tests=[];
for(const v of proof.additional.filter(v=>v.kind==="open")){
 const p=m.cell(n,v.degree,shape,energy,energy,q(v.lo,1000000),q(v.hi,1000000),q(v.cg,1000000),q(v.jg,1000000));
 function score(cap,joint){const y=p.scoreEndpoint(q(cap,1000000),q(joint,1000000));return y[0]*1000000000000n>goal*y[1];}
 const z=p.scoreEndpoint(q(v.cg,1000000),q(v.jg,1000000));assert(z[0]*p.endpoint[1]===z[1]*p.endpoint[0]);
 function threshold(base,max,ok){let lo=base,hi=Math.max(lo+1,4000000);if(!ok(hi))return max;if(ok(lo))return lo;
  while(hi>lo+1){const t=Math.floor((lo+hi)/2);if(ok(t))hi=t;else lo=t;}assert(ok(hi));return Math.min(max,hi);}
 const cap=threshold(v.cg,capBound,t=>score(t,v.jg)),joint=threshold(v.jg,jointBound,t=>score(v.cg,t));tests.push([v.lo,-v.hi,-v.gm,-cap,-joint]);
}
const axes=[[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]];
for(let z=2;z<5;z++)for(const t of [1,4,12,32,96])for(let r=0;r<2;r++){const x=[0,0,0,0,0];x[r]=t;x[z]=1;axes.push(x);}
for(let z=3;z<5;z++)for(const s of [1,4,16])for(const t of [-48,-12,0,12,48]){const x=[0,0,0,0,0];x[t<0?1:0]=Math.abs(t);x[2]=s;x[z]=1;axes.push(x);}
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),num=axes.length;
const scores=Array.from({length:n},(_,i)=>Array.from({length:n},(_,k)=>{
 if(!i||!k||(i-k)**2+Math.abs(i-k)>L)return null;const t=BigInt(k-i),e=t*t;
 const b=[c.w3[i]*e,-c.w2[i]*e,-2n*h.f[i]*t,-2n*c.a[i]*t,-2n*j.a[i]*t].map(Number),v=axes.map(a=>dot(a,b));
 assert(v.every(x=>Number.isSafeInteger(x)&&Math.abs(x)<Number.MAX_SAFE_INTEGER/n));return v;}));
const bound=tests.map(t=>axes.map(a=>{const v=L*dot(a,t);assert(Number.isSafeInteger(v));return v;}));
const layers=[],stats=visit(n,L,(i,keys,next,data)=>{const e=Uint32Array.from(data),offsets=new Uint32Array(keys.length+1);
 for(let k=0;k<e.length;k+=3)offsets[e[k]+1]+=3;for(let k=0;k<keys.length;k++)offsets[k+1]+=offsets[k];layers.push({i,e,offsets,size:keys.length});});
let suffix=new Float64Array(num);for(let k=layers.length-1;k>=0;k--){const l=layers[k];l.suffix=suffix;const prev=new Float64Array(num*l.size);prev.fill(-Infinity);
 for(let u=0;u<l.e.length;u+=3){const a=l.e[u]*num,b=l.e[u+1]*num,v=scores[l.i][l.e[u+2]];for(let j=0;j<num;j++){const z=v[j]+suffix[b+j];if(z>prev[a+j])prev[a+j]=z;}}suffix=prev;}
const rows=[],perm=Array(n).fill(0),acc=new Float64Array(num);let nodes=0;
function search(k,id,valid){if(!valid.length)return;if(k===n-1){rows.push(perm.flatMap((v,i)=>v===i?[]:[[i,v]]));return;}nodes++;const l=layers[k];
 for(let u=l.offsets[id];u<l.offsets[id+1];u+=3){const v=l.e[u+2],dest=l.e[u+1],off=num*dest,cost=scores[l.i][v],ok=valid.filter(j=>{for(let p=0;p<num;p++)if(acc[p]+cost[p]+l.suffix[off+p]<bound[j][p])return false;return true;});
 if(!ok.length)continue;for(let t=0;t<num;t++)acc[t]+=cost[t];perm[l.i]=v;search(k+1,dest,ok);for(let t=0;t<num;t++)acc[t]-=cost[t];}}
search(0,0,bound.map((_,i)=>i));console.log(JSON.stringify({n,L,tests,stats,nodes,rows,leaves:rows.length,limited:false}));
