'use strict';
function independentReplay(menu,original,target){
 const Q=menu.packet,si=original.missing_in,so=original.missing_out,U=target.settings.target, mod=(x,n)=>((x%n)+n)%n;
 const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);function same(a,b){return a.size===b.size&&[...a].every(x=>b.has(x))}
 function graph(es){let g=new Map(),inc=new Set();for(const [a,b]of es){if(!Number.isInteger(a)||!Number.isInteger(b)||a===b||g.has(a)||inc.has(b))throw Error("bad directed degree");g.set(a,b);inc.add(b)}return {g,inc}}
 function bulk(t,j0,j1){const es=[];for(let j=j0;j<=j1;j++)for(const [a,b]of Q)es.push([t+8*j+a,t+8*j+b]);return es}
 function path(g,v,term,seen){while(!term.has(v)){if(!g.has(v)||seen.has(v))throw Error("missing slot or finite cycle at "+v);seen.add(v);v=g.get(v)}return v}
 function verifyCost(es){let d=1n,n=0n;function gcd(x,y){x=x<0n?-x:x;y=y<0n?-y:y;while(y){let r=x%y;x=y;y=r}return x}for(const[a,b]of es){let k=BigInt(a)*BigInt(a)-BigInt(b)*BigInt(b);if(k===0n)throw Error("zero denominator");let g=gcd(d,k),l=d/g;n=n*(k/g)+l;d=l*k;g=gcd(n,d);n/=g;d/=g}if(n!==0n)throw Error("exact cost failure")}
 function upper(C){let holes=k=>new Set(Q.flatMap(e=>{let xs=[];for(let u=C-e[k]-8;u>=0;u-=8)xs.push(C-u);return xs})),ho=holes(0),hi=holes(1),up=[-192,-184,-190,-182],down=[-191,-183,-175],term=new Set([...ho,...down]);let {g}=graph(bulk(0,-60,0));let map={};for(const [tag,v]of [...[...hi].map(x=>["in:"+x,x]),...up.map((x,i)=>["up:"+i,x])]){let end=path(g,v,term,new Set());map[tag]=ho.has(end)?["out",end]:["down",down.indexOf(end)]}return {ho,hi,map}}
 function traceLow(t,r){let {g}=graph([...r.edges,...bulk(t,0,70)]);let entries=[r.source,...si,t+241,t+249,t+257],exits=[...so,t+240,t+248,t+242,t+250],seen=new Set(),term=new Set(exits);let L=entries.map(v=>exits.indexOf(path(g,v,term,seen)));if(new Set(L).size!==6||!eq(L,r.wiring)||r.edges.some(e=>!seen.has(e[0])))throw Error("low trace mismatch");return L}
 function rotate(U,m){return U.map((_,i)=>{let j=i<2?i:i<4?2+mod(i-2-m,2):4+mod(i-4-m,2),k=U[j];return k<3?k:3+mod(k-3+m,3)})}
 function closed(L,A){let i=0,k=0;do{i=A[L[i]];k++}while(i!==0&&k<=6);return i===0&&k===6}
 function exposed(t,C,m,r,L,front){
  let off=t+8*m,n=off+C,es=[...r.edges,...bulk(t,0,m)],{g,inc}=graph(es),dom=new Set(Array.from({length:n},(_,i)=>i+1));
  if(es.some(e=>e.some(x=>!dom.has(x))))throw Error("out-of-range");
  let starts=new Set([...dom].filter(x=>!inc.has(x))),ends=new Set([...dom].filter(x=>!g.has(x)));
  if(!same(starts,new Set([r.source,...si,...[...front.hi].map(x=>x+off)]))||!same(ends,new Set([...so,...[...front.ho].map(x=>x+off)])))throw Error("exposed degrees");
  let seen=new Set();
  for(let v of starts){let tag=v===r.source?["entry",0]:si.includes(v)?["entry",1+si.indexOf(v)]:["in",v-off];let end=path(g,v,ends,seen);
   for(let step=0;;step++){if(step>100)throw Error("abstract transfer cycle");let [kind,j]=tag;
    if(kind==="out"){if(end!==off+j)throw Error("upper exposed mismatch");break}
    if(kind==="lowout"){if(end!==so[j])throw Error("low exposed mismatch");break}
    if(kind==="in"||kind==="up"){tag=front.map[kind+":"+j];if(!tag)throw Error("undefined upper transfer")}
    else{let z=L[kind==="entry"?j:3+mod(j+m,3)];if(z<2)tag=["lowout",z];else{let w=z-2;tag=["up",2*Math.floor(w/2)+mod(w%2-m,2)]}}
   }
  }
  if(seen.size!==g.size)throw Error("finite cycle or uncovered edge");verifyCost(es)
 }
 const fronts=[26,70,95].map(C=>[C,upper(C)]),selected=[];let finite=0,checks=0;
 for(let t=22;t<=29;t++){let r=target.results.find(x=>x.t===t)||original.results.find(x=>x.t===t);let data=r.records.map(x=>({r:x,L:traceLow(t,x)}));for(const {r}of data){verifyCost(r.edges);checks++}
  for(let m=2;m<=7;m++){let A=rotate(U,m),i=data.findIndex(x=>closed(x.L,A));if(i<0)throw Error("missing target spin");let {r,L}=data[i];for(const [C,F]of fronts){exposed(t,C,m,r,L,F);finite++}selected.push({t,m,record_index:i,lower:r,upper_map:A,source:t&&r.source})}
 }
 return {scope:"abstract upper wiring only; no physical upper cap, no full Hamiltonian path, no Lean root",U,orientation:original.orientation,missing_in:si,missing_out:so,lower_forests_replayed:checks,abstract_cases:selected.length,exposed_finite_checks:finite,checked_C:fronts.map(x=>x[0]),selected}
}
if(require.main===module){const fs=require('fs');console.log(JSON.stringify(independentReplay(...process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p,'utf8')))),null,2))}
