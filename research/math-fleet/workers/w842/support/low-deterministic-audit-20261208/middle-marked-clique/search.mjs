import { readFileSync } from 'node:fs';
function search(input){
const pairs=input.trim().split("\n").slice(1).map(s=>s.split(",").map(Number));
const parts=[];function rec(p){if(p.length===5){parts.push({p,t:1+Math.max(...p),u:new Set([p[0],p[1],p[2],p[4]]).size});return}for(let i=0;i<=1+Math.max(...p);i++)rec([...p,i])}rec([0]);
function divisors(n){let v=[];for(let a=2;a*a<=n;a++)if(n%a===0){v.push([a,n/a]);if(a*a!==n)v.push([n/a,a])}return v}
const T=j=>j*(j-1)/2;
let count=0;const out=[],miss=[];
for(const [m,c] of pairs){let w=null;const ds=Array.from({length: T(32)+6},(_,s)=>divisors(m-s));outer:for(let r=2;r<=32;r++)for(let t=1;t<=5;t++)for(const [a,b] of divisors(c-T(r)-t)){if(a<=r||a+T(r)+5>=m||b+T(r)+5>=m)continue;for(const {p,t:pt,u} of parts){if(pt!==t)continue;count++;let bad=false;for(let j=0;j<=r&&!bad;j++){for(const [x,y] of ds[T(j)+t]){if(x>a||y>b||x<=j||x-j>a-r)continue;bad=true;break}if(!bad&&j>=2)for(const [x,y] of ds[T(j)+u]){if(x===j&&y<=b){bad=true;break}}}if(!bad){w={m,c,a,b,r,p:p.join("")};break outer}}}if(w)out.push(w);else miss.push([m,c])}
return {count,out,miss};
}
const {count,out,miss}=search(readFileSync(new URL('./input.csv',import.meta.url),'utf8'));
console.log(JSON.stringify({count,witnesses:out.length,residuals:miss.length}));
console.log('m,c,a,b,r,p');
for(const w of out) console.log([w.m,w.c,w.a,w.b,w.r,w.p].join(','));
