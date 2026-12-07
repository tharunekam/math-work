import fs from 'node:fs';
const lean=fs.readFileSync(new URL('./AbsoluteStar.lean',import.meta.url),'utf8');
const tokens=lean.match(/def certificates : List Nat := \[([0-9,]+)\]/);
if(!tokens)throw Error('certificate array missing');
const ws=tokens[1].split(',').map(Number),ex=[];
for(const h of [1,-1])for(const b of [4,6])for(const [u,v]of [[b,-8],[-8,b]])ex.push([h*u,h*v]);
const md=x=>(x%60+60)%60,lo0=[1000,866,500,0,-500,-867,-1000],hi0=[1000,867,500,0,-500,-866,-1000];
function bound(raw,k,upper){let sum=0;for(const a of raw)for(const b of raw){const l=md((a-b)*k),m=Math.min(l,60-l),j=Math.floor((m+2)/5),d=Math.abs(m-5*j);
sum+=upper?Math.min(1000,hi0[j]+105*d):Math.max(-1000,lo0[j]-105*d);}return sum;}
function opts(a,j,k){const permits=(b,q)=>b===-q||ex.some(([i,v])=>i===b&&v===q),out=[];for(let q=-9;q<=9;q++)if(q&&(permits(j-a,q)||permits(k-a,q)))out.push(q);return out;}
let count=0,min=Infinity;
for(let b=1;b<10;b++)for(let c=b+1;c<10;c++)for(const d of opts(0,b,c))for(const e of opts(b,0,c))for(const h of opts(c,0,b)){
const M=[[],[0],[b],[c],[0,d+30],[b,b+e+30],[c,c+h+30]],disp=(i,j)=>[...M[i],...M[j].map(i=>i+30)];
const t=ws[count++],k=Math.floor(t/64),i=Math.floor(t/8)%8,j=t%8;if(![1,7,11,13,17,19,23,29].includes(k)||j>=i||i>=7)throw Error('invalid witness');
const gap=bound(disp(i,j),k,false)-bound(disp(5,e>0?3:1),k,true);if(gap<=0)throw Error('failed physical inequality');min=Math.min(gap,min);}
if(count!==714||ws.length!==count||min!==1110)throw Error('unexpected replay statistics');
console.log(JSON.stringify({cases:count,leastScaledSquaredGap:min}));