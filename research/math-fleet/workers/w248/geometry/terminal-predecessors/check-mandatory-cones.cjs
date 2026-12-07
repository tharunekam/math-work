'use strict';
function gates(maxm){
const inv=w=>Array.from(w).reverse().map(x=>x==='a'?'b':x==='b'?'a':x).join('');
function mul(x,y){let w=x;for(const t of y){const p=w.at(-1);if(!p||((p==='S')!==(t==='S'))){w+=t;continue}w=w.slice(0,-1);if(t!=='S'&&p===t)w+=t==='a'?'b':'a'}return w}
const gens=['S','Sa','bS'],N=x=>gens.map(v=>mul(x,v)),layers=[['']],d=new Map([['',0]]);
for(let i=1;i<=2*maxm+6;i++){const L=[];for(const x of layers.at(-1))for(const y of N(x))if(!d.has(y)){d.set(y,i);L.push(y)}layers.push(L)}
const depth=w=>w.replaceAll('S','').length;
function cone(x){for(const t of gens.slice(1)){const p=mul(x,t+t);if(depth(p)===depth(x)+2)return p}throw Error('outgoing')}
const output=[];for(let m=0;m<=maxm;m++){const L=layers[m],prefix=new Map(L.map((g,i)=>[g,i]));for(let r=m+1;r<=2*m+6;r++)for(const x of layers[r]){let p;for(const y of N(x))if(d.get(y)===r-1){const val=prefix.get(y);if(p===undefined)p=val;else if(val!==p)p=-1}prefix.set(x,p)}
let largest=0,empty=0;for(let i=0;i<L.length;i++)for(let j=0;j<L.length;j++){const p=cone(L[i]),q=cone(L[j]);const a=p.at(-1),b=q.at(-1),fix=(a==='S')===(b==='S')?(a==='S'?'a':'S'):'';const w=mul(mul(p,fix),inv(q));if(!w.startsWith(p)||!inv(w).startsWith(q)||prefix.get(w)!==i||prefix.get(inv(w))!==j)throw Error('gate pair at '+m+' '+i+' '+j);largest=Math.max(largest,d.get(w));if(!fix)empty++}output.push({m,sphere:L.length,orderedPairs:L.length**2,maxConnectorLength:largest,emptyBridges:empty})}return {radius:2*maxm+6,states:d.size,output}}

const report=gates(7);if(report.states!==92730||report.output.reduce((s,x)=>s+x.orderedPairs,0)!==7466)throw Error('mandatory geodesic cone');console.log(JSON.stringify(report,null,2));
