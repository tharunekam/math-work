function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0?-a:a}

function lcm(a,b){return a*b/gcd(a,b)}

function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}

function config(qs){let b=qs.length,M=1;for(let i=1;i<b;i++)M=lcm(M,i);let D=4*lcm(M,b);let bounds=qs.map((q,i)=>qs.reduce((s,r,j)=>s+(j===i?0:2*(q-1)*(r-1)*M/Math.abs(j-i)),0));let a=1+4*Math.floor((Math.max(2*Math.max(...bounds),2*(Math.max(...qs)-1)**2)+1000)/4);while(!qs.every((_,i)=>prime(a+i*D)))a+=4;let Q=qs.map((_,i)=>a+i*D),C=Q.slice();C[b-1]+=4;while(!prime(C[b-1]))C[b-1]+=4;return {M,D,Q,C}}

function words(qs,diff,visit){let d=[];function go(i,par){if(i===qs.length){visit(d,par);return}let q=qs[i];for(let x=diff?1-q:0;x<q;x++)for(let y=diff?1-q:0;y<q;y++){d.push([x,y]);go(i+1,par^(Math.abs(x+y)%2));d.pop()}}go(0,0)}

function calc(qs){let b=qs.length,{M,D,Q,C}=config(qs),ws=[Q,C].map(q=>q.map(p=>q.reduce((a,r)=>a*BigInt(r),1n)/BigInt(p)));let n=qs.reduce((a,q)=>a*q*q,1)/2,G=new Set(),H=new Map(),L=[new Set(),new Set()],count=0,witness=null;
function point(d,w){let x=0n,y=0n;for(let i=0;i<b;i++){x+=BigInt(d[i][0])*w[i];y+=BigInt(d[i][1])*w[i]}return [x,y]}
function norm(d){return d[0]*d[0]+d[1]*d[1]}
words(qs,true,(d,par)=>{if(!par)return;count++;let t=d.map(a=>a[0]**2+a[1]**2),h=Array(b).fill(0),g=[];for(let i=0;i<b;i++)for(let j=i+1;j<b;j++){let v=d[i][0]*d[j][0]+d[i][1]*d[j][1];g.push(v);h[i]+=M/(j-i)*v;h[j]-=M/(j-i)*v}
let gk=t.concat(g).join(","),hk=t.concat(h).join(",");G.add(gk);if(!H.has(hk))H.set(hk,{g:gk,d:d.map(x=>x.slice())});else if(!witness){let a=H.get(hk);if(a.g!==gk&&d.every((x,j)=>[0,1].every(k=>Math.max(0,x[k],a.d[j][k])-Math.min(0,x[k],a.d[j][k])<qs[j])))witness=[a.d,d.map(x=>x.slice())]}
for(let k=0;k<2;k++)L[k].add(norm(point(d,ws[k])))});
if(H.size!==L[0].size||count!==(qs.reduce((a,q)=>a*(2*q-1)**2,1)-1)/2)throw Error("decoder or word count");
let gs=L.map(s=>{let g=0n;for(let a of s)g=gcd(g,a);return Number(g)});if(gs.some(g=>g!==1))throw Error("gcd");
let direct=[];if(n<=700)for(let k=0;k<2;k++){let colors=[[],[]];words(qs,false,(d,p)=>colors[p].push(point(d,ws[k])));if(colors.some(a=>a.length!==n)||new Set(colors.flat().map(a=>a.join(","))).size!==2*n)throw Error("points");let spec=new Set(),hist=[];for(let c=0;c<2;c++){let h=new Map();for(let a of colors[c]){let f=new Map(),m=0;for(let z of colors[1-c]){let v=norm([a[0]-z[0],a[1]-z[1]]);spec.add(v);let j=(f.get(v)||0)+1;f.set(v,j);m=Math.max(m,j)}h.set(m,(h.get(m)||0)+1)}hist.push([...h].sort((a,b)=>a[0]-b[0]))}if(spec.size!==L[k].size||[...spec].some(v=>!L[k].has(v)))throw Error("direct mismatch");direct.push(hist)}
let side=2;while(side*side<2*n)side+=2;let gridSet=new Set();if(n<=1500){let c=[[],[]];for(let x=0;x<side;x++)for(let y=0;y<side;y++)c[(x+y)%2].push([x,y]);for(let [x,y] of c[0].slice(0,n))for(let [u,v] of c[1].slice(0,n))gridSet.add((x-u)**2+(y-v)**2)}else for(let x=0;x<side;x++)for(let y=0;y<side;y++)if((x+y)%2)gridSet.add(x*x+y*y);
return {qs,n,M,D,Q,C,words:count,gram:G.size,ap:L[0].size,control:L[1].size,gcd:gs,witness,direct,grid:gridSet.size,grid_exact:n<=1500}}
const cases=[[2,2,2,2],[2,2,3,3],[2,3,3,3],[2,3,4,4],[2,2,2,2,2],[3,3,3,4]];
console.log(JSON.stringify(cases.map(calc)));
