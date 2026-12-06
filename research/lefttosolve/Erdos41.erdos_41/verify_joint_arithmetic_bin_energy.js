function regression(){
let seed=1234; const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
const assert=(v,msg)=>{if(!v)throw Error(msg)};
const b3=A=>{let S=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){let v=A[i]+A[j]+A[k];if(S.has(v))return false;S.add(v)}return true};
const mod=(x,q)=>((x%q)+q)%q;
const hist=(a,pi)=>{let h=new Map();for(let x of a){let k=pi(x).join(",");h.set(k,(h.get(k)||0)+1)}return h};
let configs=0,labels=0,carryChecks=0,anchorChecks=0,energyChecks=0;
let rows=[[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]];
for(let k=0;k<35;k++){let a=[0];while(a.length<12){let x=a.at(-1)+1+rnd(9);while(!b3([...a,x]))x++;a.push(x)}rows.push(a)}
for(const a of rows){assert(b3(a),"row");for(let d=2;d<=12;d++){let H=2**d;let P=a.filter(x=>x<H),late=a.filter(x=>x>=H);if(!P.length||!late.length)continue;
let bins=new Map();for(let x of late){let k=Math.floor(x/H);if(!bins.has(k))bins.set(k,[]);bins.get(k).push(x)}
let projections=[];for(let q of [1,2,3,5,7,Math.max(1,H/2),H])projections.push({r:[q],pi:x=>[mod(x,q)],D:1});
for(let trial=0;trial<8;trial++){let bits=Array.from({length:d},()=>rnd(5)<2),blocks=[];for(let i=0;i<d;){if(!bits[i]){i++;continue}let j=i+1;while(j<d&&bits[j])j++;blocks.push([i,j-i]);i=j}if(!blocks.length)continue;projections.push({r:blocks.map(([l,k])=>2**k),pi:x=>blocks.map(([l,k])=>mod(Math.floor(x/2**l),2**k)),D:3**blocks.length})}
for(let {r,pi,D} of projections){configs++;let R=r.reduce((x,y)=>x*y,1),u=hist(P,pi),p=P.length,C=D*(Math.floor(3*H/R)+1);
let eu=[...u.values()].reduce((s,x)=>s+x*x,0),um=Math.max(...u.values()),T=eu-p;assert(um*T<=2*C&&T*T<=2*C*p,"anchor bound");anchorChecks+=2;
let L=new Set(),weighted=0,energy=0;for(let B of bins.values()){
let conv=new Map();for(let x of P)for(let y of B){let aa=pi(x),bb=pi(y),k=aa.map((v,i)=>mod(v+bb[i],r[i])).join(",");conv.set(k,(conv.get(k)||0)+1)}
energy+=[...conv.values()].reduce((s,x)=>s+x*x,0);
for(let x of P)for(let y of B)for(let z of B)if(y!==z){let val=x+y-z;assert(!L.has(val),"duplicate signed label");L.add(val);labels++;let target=pi(x).map((v,i)=>mod(v+pi(y)[i]-pi(z)[i],r[i]));let actual=pi(val);for(let i=0;i<r.length;i++){let diff=mod(actual[i]-target[i],r[i]);assert(D===1?diff===0:[0,1,r[i]-1].includes(diff),"carry");carryChecks++}weighted+=u.get(target.join(","))||0;}
}
assert(energy===weighted+late.length*eu,"energy identity");assert(weighted<=p*C,"capacity");assert(energy<=p*C+late.length*eu,"energy bound");energyChecks+=3;
}}
}return {rows:rows.length,configs,labels,carryChecks,anchorChecks,energyChecks}}
console.log(JSON.stringify(regression(),null,2));
