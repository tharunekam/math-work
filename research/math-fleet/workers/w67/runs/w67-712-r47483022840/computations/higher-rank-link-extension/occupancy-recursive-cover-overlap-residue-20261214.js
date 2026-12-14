// Standalone exact witness and scalar inequality replay
function verify(){
const q=9,r=5,t=4,keys=["11111","2111","221","311","32"],rates=[371,63000,194040,158760,17280000],marked="0125 0126 0137 0148 0238 0247 0345 0346 0567 0568 0578 1234 1258 1267 1356 1378 1457 1468 2357 2368 2456 2478 3458 3467 5678".split(" ");
const gcd=(a,b)=>{if(a<0n)a=-a;while(b){let r=a%b;a=b;b=r}return a};
const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);let g=gcd(n,d);return[n/g,d/g]},add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),scale=(a,n)=>Q(a[0]*BigInt(n),a[1]);
const comb=(a,k)=>k===0?[[]]:a.flatMap((v,i)=>comb(a.slice(i+1),k-1).map(x=>[v,...x])),lab=Array.from({length:q},(_,i)=>i),subs=k=>comb(lab,k).map(x=>x.join("")),contains=(a,b)=>[...b].every(x=>a.includes(x)),blocks=subs(t),faces=subs(t-1),parents=subs(t+1);
const d=faces.map(f=>marked.filter(b=>contains(b,f)).length);if(d.some(v=>v===0)||new Set(marked).size!==25||marked.some(b=>!blocks.includes(b)))throw Error("cover");
const b=Array(t+2).fill(0);for(let p of parents)b[marked.filter(x=>contains(p,x)).length]++;
if(String(b)!=="14,101,10,0,1,0")throw Error("histogram");
const rate=Object.fromEntries(keys.map((k,i)=>[k,rates[i]])),key=x=>x.filter(Boolean).sort((a,b)=>b-a).join("");
function integ(w,es){let p=new Map([[0,1n]]);for(let e of es){for(let [v,c] of [...p])p.set(v+e,(p.get(v+e)||0n)-c)}let s=Q(0);for(let [v,c] of p)if(c)s=add(s,Q(c*BigInt(w),BigInt(w+v)));return s}
let score=Q(0);
for(let k of keys){let x=[...k].map(Number),occ=[],abs=[];for(let i=0;i<=x.length;i++){let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let cs=y.map((_,j)=>key(y.map((v,l)=>v-(j===l?1:0))));if(cs.includes("41"))continue;cs.splice(cs.indexOf(k),1);let e=cs.reduce((s,c)=>s+rate[c],0);if(i===x.length)abs=Array(q-x.length).fill(e);else occ.push(e)}
if(x.length===5)score=add(score,scale(integ(rate[k],occ.concat(abs.slice(t))),120*(blocks.length-marked.length)));
else if(x.length===4){for(let j=0;j<b.length;j++)score=add(score,scale(integ(rate[k],occ.concat(abs.slice(j))),240*b[j]))}
else{let mass=1;for(let i=0;i<x.length;i++)mass*=q-i;let counts={};for(let v of x)counts[v]=(counts[v]||0)+1;let fac=n=>n<2?1:n*fac(n-1);for(let v of Object.values(counts))mass/=fac(v);mass*=120;for(let v of x)mass/=fac(v);score=add(score,scale(integ(rate[k],occ.concat(abs)),mass))}
}
let density=Q(score[0],score[1]*BigInt(q**r-q)),floor=String(density[0]*10n**50n/density[1]);
if(floor!=="53954293959189929355086079371651157781464077021567")throw Error("floor");
let C=(n,k)=>{let s=1;for(let i=1;i<=k;i++)s=s*(n-i+1)/i;return Math.round(s)},checks=0;
for(let rr=1;rr<=101;rr+=2)for(let s=1;s<=rr*(rr+2);s+=2){let cap=Math.floor(s/rr)*C(rr,2)+C(s%rr,2);if(2*cap>rr*(s-1))throw Error("cap");checks++}
return {floor,rates,marked,parentHistogram:b,faceHistogram:Object.fromEntries([...new Set(d)].map(v=>[v,d.filter(x=>x===v).length])),scalarCapChecks:checks}
}
console.log(JSON.stringify(verify(),null,2));
