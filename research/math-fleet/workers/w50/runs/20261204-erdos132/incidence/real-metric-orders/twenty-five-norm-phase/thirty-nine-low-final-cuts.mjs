import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
const norm=(a,b)=>((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2)%5;
const pack=(x,y)=>(x%5+5)%5+5*((y%5+5)%5);
const V=Array.from({length:25},(_,i)=>i),sum=(a,f)=>a.reduce((s,x)=>s+f(x),0),choose2=n=>n*(n-1)/2;
function orbit(U){const M=new Set();for(const a of V)for(const b of V.slice(1))for(const e of [1,-1]){const q=U.map(z=>{const x=z%5,y=e*(z/5|0),u=b%5,v=b/5|0;return pack(a%5+x*u-2*y*v,(a/5|0)+x*v+y*u);});M.add(q.reduce((s,w)=>s|1<<w,0));}return M;}
function assert(x){if(!x)throw Error("finite certificate disagreement");}
function grade(rows,db10,db11){const seven=db11.examples.filter(q=>q.m===7&&q.maximum>=0),six25=db11.examples.filter(q=>q.m===6&&q.maximum>=24),five25=db10.examples.filter(q=>q.m===5&&q.maximum>=23);
 assert(seven.length===1&&seven[0].maximum===17&&six25.length===1&&six25[0].maximum===25&&five25.length===1&&five25[0].maximum===25);
 assert(!db10.examples.some(q=>q.m>=6&&q.maximum>=23));
 const star=seven[0].U,bank=orbit(star),mask=star.reduce((s,q)=>s|1<<q,0);
 let extensions=0;for(const p of V)if(!(mask>>p&1)){const M=mask|1<<p;if(star.every(q=>bank.has(M^(1<<q))))extensions++;}
 assert(!extensions);const hist=q=>{const h=[0,0,0,0,0];for(let i=0;i<q.length;i++)for(let j=0;j<i;j++)h[norm(q[i],q[j])]++;return h;};
 const six=hist(six25[0].U),four=hist(five25[0].U);const markedNorms=six.filter(Boolean).length,lineNorms=four.filter(Boolean).length;assert(markedNorms===3&&lineNorms===2);
 let cliqueBound=0;for(let a=1;a<=4;a++)for(let b=1;b<a;b++){function grow(S,t){cliqueBound=Math.max(cliqueBound,S.length);for(let i=t;i<V.length;i++)if(S.every(j=>[a,b].includes(norm(i,j))))grow([...S,i],i+1);}grow([0],1);}assert(cliqueBound===5);
 const histCuts={};for(const row of rows){const {weights,n,K,k,c,parts}=row,L=n+1,large=parts.at(-1),parent=weights.at(-1);let label;
 if(k===2&&c===8){const r=parts.map(g=>g.filter(w=>w===4).length),t=parts.map(g=>g.filter(w=>w===3).length),b=sum(parts,g=>g.filter(w=>w===2).length),R=sum(r,x=>x),T=sum(t,x=>x),delta=5*R+3*T+b-L;
 const possible=t.reduce((n,v,i)=>n+(r[i]?Math.min(v,Math.max(0,3-r[i])):v),0);assert(T-delta>possible);label="short-triangle demands";
 }else if(k===1&&(c===10||c===11)){assert(parts.every(g=>g.every(w=>w===1||w===2)));const d=large.filter(w=>w===2).length,s=large.length;
 if(d>=8){label="every eight marks contains a forbidden seven";}else if(d>=7&&s>17||c===10&&d>=6&&s>=23){label="occupied-support limit";}
 else if(c===11&&d===6&&s===25){const outside=sum(weights.slice(0,-1),choose2),cap=markedNorms*(75+6*d)+choose2(d)+outside;assert(cap<3*markedNorms*L);label="three marked norm banks";}
 else if(c===10&&d===5&&s===25){const outside=sum(weights.slice(0,-1),q=>choose2(q)-Math.max(0,q-cliqueBound)),cap=lineNorms*(75+6*d)+choose2(d)+outside;assert(cap<3*lineNorms*L);label="two line-norm banks and missing small-parent edges";}
 else throw Error(JSON.stringify({row,d,s}));}else throw Error(JSON.stringify(row));histCuts[label]=(histCuts[label]||0)+1;}
 return {input:rows.length,sixMarkRepresentative:six25[0].U,sixMarkPairs:six,sevenMarkRepresentative:star,sevenMarkOrbit:bank.size,compatibleEightMarkExtensions:extensions,fiveMarkRepresentative:five25[0].U,fiveMarkPairs:four,twoNormCliqueBound:cliqueBound,histCuts,unresolved:0};}
const input=JSON.parse(readFileSync(new URL("./thirty-nine-first-nested-cuts.json",import.meta.url),"utf8"));
function marks(c){return JSON.parse(execFileSync(process.execPath,["congruent-segment-occupied-support.mjs","7",String(c),"diameter","--examples-at","0"],{encoding:"utf8"}));}
console.log(JSON.stringify(grade(input.unresolved,marks(10),marks(11)),null,2));
