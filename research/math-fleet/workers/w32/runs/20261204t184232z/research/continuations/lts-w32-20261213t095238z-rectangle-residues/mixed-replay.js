function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}

function norm(x,y){return x*x+y*y}

function make(pairs,types){let ps=pairs.map(([a,b])=>a*a+b*b),P=ps.reduce((a,p)=>a*BigInt(p),1n),A=[[0n,0n,[]]],B=[[0n,0n,[]]];
for(let j=0;j<ps.length;j++){let [a,b]=pairs[j].map(BigInt),c=P/BigInt(ps[j]),gamma=[[a,b],[-a,-b]],cross=[...gamma,[a,-b],[-a,b]],zero=[[0n,0n]],U,V;
switch(types[j]){case "L":U=gamma;V=gamma;break;case "A":U=zero;V=cross;break;case "B":U=cross;V=zero;break;case "R":U=[[a,0n],[-a,0n]];V=[[0n,b],[0n,-b]];break;default:throw Error("type")}
let ext=(S,W)=>S.flatMap(([x,y,tag])=>W.map(([u,v],t)=>{if(j%2)[u,v]=[-v,u];return [x+c*u,y+c*v,[...tag,t]]}));
A=ext(A,U);B=ext(B,V)}
return {ps,P,A,B}}

function measure(A,B,P,ps,types){let K=new Set(),V=new Set(),g=0n,R=0n,checks=0,sharp=0,stats=[];if(A.length!==B.length||new Set([...A,...B].map(z=>z[0]+","+z[1])).size!==A.length+B.length)throw Error("disjoint");
for(let [x,y] of [...A,...B]){let r=norm(x,y);if(r>R)R=r}
for(let side=0;side<2;side++){let S=side?B:A,T=side?A:B,max=0,coll=0,active=0;for(let [x,y] of S){let F=new Map();for(let b of T){let dx=x-b[0],dy=y-b[1],L=norm(dx,dy);if(!L||L%P)throw Error("label");if(!side){K.add(L);V.add(dx+","+dy);g=gcd(g,L)}let c=F.get(L);if(!c)F.set(L,[b]);else c.push(b)}
let h=0;for(let C of F.values()){h=Math.max(h,C.length);for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++){coll++;let a=C[i],b=C[j],d=norm(a[0]-b[0],a[1]-b[1]);for(let k=0;k<ps.length;k++){let p=BigInt(ps[k]),exp=0,t=types[k];if(t==="L")exp=1;else if(t==="R")exp=a[2][k]===b[2][k]?3:0;else if((side===0&&t==="B")||(side===1&&t==="A"))exp=3;else exp=(a[2][k]>>1)===(b[2][k]>>1)?1:0;
if(exp){if(d%(p**BigInt(exp)))throw Error("mixed secant");if(d%(p**BigInt(exp+1)))sharp++}checks++}}}
if(h>1)active++;max=Math.max(max,h)}stats.push({max,coll,active})}
return {n:A.length,K:K.size,differences:V.size,gcd:String(g),P:String(P),R2:String(R),ratioR2:Number(R)/Number(P*P),subperiod:R<P*P,stats,checks,sharp}}

function run(){let pools=[[[2,1],[3,2],[28,15],[23,22],[30,11],[32,3]],[[10,1],[10,3],[8,7],[11,4],[232,215],[291,124],[310,63],[253,190]],[[100,3],[89,46],[94,35],[87,50],[93,38],[2900,1261],[2579,1830],[2720,1613],[3158,165],[2785,1498]]],out=[];
for(let pairs of pools){let k=pairs.length;for(let mode of ["mixed","heavy-stars","line-rect"]){let types=Array(k).fill("L");if(mode==="mixed"){types[0]="A";types[k-1]="B";types[k>>1]="R"}else if(mode==="heavy-stars"){types[0]="A";types[1]="B";types[k-2]="A";types[k-1]="B"}else types[k>>1]="R";
let {P,ps,A,B}=make(pairs,types);out.push({pairs,mode,types,mask:"full",...measure(A,B,P,ps,types)});
let cmp=(a,b)=>{let d=norm(a[0],a[1])-norm(b[0],b[1]);return d<0n?-1:d>0n?1:0};A.sort(cmp);B.sort(cmp);out.push({pairs,mode,types,mask:"shortest-half",...measure(A.slice(0,A.length/2),B.slice(0,B.length/2),P,ps,types)})}}return out}
console.log(JSON.stringify(run(),null,2));
