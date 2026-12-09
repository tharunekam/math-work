'use strict';
const T6=require('./seven-core-transversal-index.cjs'),T7=require('./singleton-octad-overlaps.cjs');
function subsets(n,k){const r=[];function step(v,s){if(v.length===k){r.push(v.slice());return;}for(let i=s;i<n;i++){v.push(i);step(v,i+1);v.pop();}}step([],0);return r;}
const encode=a=>a.reduce((s,v)=>7*s+v,0),pop=x=>{let t=0;for(;x;x&=x-1)t++;return t;};
const levels=[{one:Uint8Array.of(0),two:Uint8Array.of(0)}];
for(let n=1;n<=7;n++){const prev=levels.at(-1),size=7**n,one=new Uint8Array(size),two=new Uint8Array(size);
 for(let k=0;k<prev.one.length;k++)for(let i=0;i<7;i++){const j=7*k+i,v=1<<i;one[j]=prev.one[k]|v;two[j]=prev.two[k]|(prev.one[k]&v);}levels.push({one,two});}
function prepare(n,small,octads){
 const R6=T6.resolver(small),R7=T7.resolver(octads),S6=subsets(n,6),S7=subsets(n,7);
 function signature(raw,k){const deg=Array.from({length:k},()=>Array(7).fill(0)),count=Array(7).fill(0),e=(k===6?T6:T7).E6;for(let j=0;j<raw.length;j++){const c=raw[j],[a,b]=e[j];deg[a][c]++;deg[b][c]++;count[c]++;}return count.sort((a,b)=>a-b).join(',')+'|'+deg.map(r=>r.sort((a,b)=>a-b).join('')).sort().join(',');}
 const sig6=new Set(small.entries.map(([code])=>{const a=Array(15);for(let j=14;j>=0;j--){a[j]=code%7;code=Math.floor(code/7);}return signature(a,6);})),sig7=new Set(octads.entries.map(([code])=>signature(Array.from(code,Number),7)));
 function make(A,P){const k=P.length,raw=(k===6?T6:T7).E6.map(([i,j])=>A[P[i]][P[j]]),freq=Array(7).fill(0);for(const c of raw)freq[c]++;
  const none=freq.reduce((m,v,j)=>m|(!v?1<<j:0),0),single=freq.reduce((m,v,j)=>m|(v===1?1<<j:0),0);
  const allow=new Set((k===6?(none&&sig6.has(signature(raw,6))?R6.extensions(raw,7):[]):((none||single)&&sig7.has(signature(raw,7))?R7.extensions(raw):[])).map(encode));let cost=0;
  if(k===6){const t=pop(none);for(let j=0;j<=t;j++){let cc=1;for(let g=1;g<=j;g++)cc=cc*(t-g+1)/g;cost+=(j%2?-1:1)*cc*(7-j)**6;}cost+=allow.size;}
  return {P,k,none,single,allow,cost};}
 function ok(t,c){const {one,two}=levels[t.k];if(t.k===6)return !(t.none&~one[c])||t.allow.has(c);
  if(t.none&~one[c])return false;return (!(t.none&~two[c])&&!(t.single&~one[c]))||t.allow.has(c);}
 function compile(A,last=-1){return [...S6.filter(S=>last<0||S.includes(last)).map(S=>make(A,S)),...S7.filter(S=>last<0||S.includes(last)).map(S=>make(A,S))];}
 return {compile,ok};
}
function addNinth(word,small,octadBook){
 const A=T6.matrix(Array.from(word,Number),8),g=prepare(8,small,octadBook),constraints=g.compile(A),six=constraints.filter(t=>t.k===6).sort((a,b)=>a.cost-b.cost)[0].P;
 const rest=Array.from({length:8},(_,i)=>i).filter(i=>!six.includes(i));
 const order=[...six,...rest],steps=Array.from({length:9},()=>[]);for(const t of constraints)steps[1+Math.max(...t.P.map(i=>order.indexOf(i)))].push(t);
 for(const row of steps)row.sort((a,b)=>a.k-b.k||a.cost-b.cost);
 const w=Array(8).fill(0),out=[],counts=Array(9).fill(0);
 function visit(h){counts[h]++;for(const t of steps[h]){let c=0;for(const i of t.P)c=7*c+w[i];if(!g.ok(t,c))return;}
  if(h===8){out.push(w.join(''));return;}for(let j=0;j<7;j++){w[order[h]]=j;visit(h+1);}
 }visit(0);return {word,order,nodes:counts,spokes:out};
}
module.exports={prepare,addNinth};
