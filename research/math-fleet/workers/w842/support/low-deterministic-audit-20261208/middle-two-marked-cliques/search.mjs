import fs from 'node:fs';
const input=fs.readFileSync(new URL('input.csv',import.meta.url),'utf8');
const rows=input.trim().split('\n').slice(1).map(l=>l.split(',').map(Number));
const C=n=>n*(n-1)/2;
const cache=new Map();function div(n){if(!cache.has(n)){let d=[];for(let i=2;i*i<=n;i++)if(n%i===0){d.push([i,n/i]);if(i*i!==n)d.push([n/i,i]);}cache.set(n,d);}return cache.get(n);}
const parts=[];function gen(p){if(p.length===5){parts.push(p);return;}for(let i=0;i<=Math.max(...p)+1;i++)gen([...p,i]);}gen([0]);const byT=Array.from({length:6},(_,t)=>parts.filter(p=>Math.max(...p)+1===t));
let hits=[],remaining=[],tests=0;for(const [m,c] of rows){let hit=null;
outer:for(let size=4;size<=26;size++)for(let r=2;r<=size-2;r++){let s=size-r;for(let t=1;t<=5;t++){let offset=C(r)+C(s);for(const [a,b] of div(c-offset-t)){if(a<=r||b<=s||Math.max(a,b)+offset+5>=m)continue;for(const p of byT[t]){tests++;let ok=true;for(let j=0;j<=r&&ok;j++)for(let k=0;k<=s&&ok;k++){let shift=C(j)+C(k);for(let z=0;z<4&&ok;z++){
let amin=(z&1)?j:Math.max(2,j+1),amax=(z&1)?j:a-r+j;
let bmin=(z&2)?k:Math.max(2,k+1),bmax=(z&2)?k:b-s+k;
if(amin<2||bmin<2||amin>amax||bmin>bmax)continue;
let B=new Set([p[0],p[1],p[2],...((z&1)?[]:[p[3]]),...((z&2)?[]:[p[4]])]).size;
for(const [x,y] of div(m-shift-B)){if(x>=amin&&x<=amax&&y>=bmin&&y<=bmax){ok=false;break;}}}}
if(ok){hit=[m,c,a,b,r,s,p.join('')];break outer;}}}}}
if(hit)hits.push(hit);else remaining.push([m,c]);}
console.log(JSON.stringify({hits:hits.length,remaining:remaining.length,tests,witnesses:hits}));
