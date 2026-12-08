'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,abs=a=>a<0n?-a:a;
const f=(a,u=0n,v=0n)=>[BigInt(a),u,v],add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),sc=(a,k)=>a.map(x=>x*k),key=r=>r.join(',');
function charts(t){
 const h=t*t,O=[4n,4n*h,(1n-t)**2n,(1n+t)**2n].map(a=>f(a)),out=[];
 const make=(name,U,V,extra)=>{const A=add(U,f(1n)),B=add(U,f(h)),P=[add(A,V),sub(A,V),add(B,sc(V,t)),sub(B,sc(V,t))],K=[...new Map([...O,...P,...extra].map(x=>[key(x),x])).values()];if(K.length!==8)throw Error('labels collide at chosen ruling');out.push({name,K,t});};
 make('four',f(0n,1n),f(0n,0n,1n),[]);
 for(let j=0;j<4;j++){const q=O[j][0];make('outer'+j,f(q-1n,1n),f(0n,1n),[f(0n,0n,1n)]);make('inner'+j,f(q-h,t),f(0n,1n),[f(0n,0n,1n)]);}
 for(const sg of [1n,-1n])make('bisector'+sg,f(0n,1n),f(1n+sg*t),[f(0n,0n,1n)]);
 return out;
}
const norm=r=>{const k=r.reduce(gcd,0n);if(!k)return [0n,0n,0n];const s=(r[1]||r[2]||r[0])<0n?-k:k;return r.map(x=>x/s);};
function solve(a,b){
 a=norm(a);b=norm(b);const d=a[1]*b[2]-a[2]*b[1];
 if(d){const m=b[0]*a[2]-a[0]*b[2],n=a[0]*b[1]-b[0]*a[1],g=gcd(d,gcd(m,n))*(d<0n?-1n:1n);return {point:[m/g,n/g,d/g]};}
 if(a[1]||a[2]){if(!b.some(Boolean)||key(a)===key(b))return {line:a};return null;}
 if(a[0])return null;if(b[1]||b[2])return {line:b};return b[0]?null:{free:true};
}
const evaluate=(a,p)=>a[0]*p[2]+a[1]*p[0]+a[2]*p[1];
function admissible(K,section){
 if(section.point){const L=K.map(w=>evaluate(w,section.point));return !L.includes(0n)&&new Set(L).size===8;}
 if(section.line){const id=key(section.line),Q=[f(0n),...K];for(let i=0;i<Q.length;i++)for(let j=0;j<i;j++)if(key(norm(sub(Q[i],Q[j])))===id)return false;}
 return true;
}
function catalogue(z){
 const {K,t}=z,lines=new Map(),points=new Map(),free=[],memo=new Map();
 for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)for(let c=0;c<8;c++)for(let d=0;d<8;d++)if(c!==d){
  const e=sub(sub(add(K[a],K[b]),add(K[c],K[d])),f(2n*(1n-t*t))),g=sub(sub(K[c],K[d]),sc(sub(K[a],K[b]),t));
  const s=solve(e,g);if(!s)continue;
  if(s.point){const k=key(s.point);if(!points.has(k)&&admissible(K,s))points.set(k,s.point);}
  else if(s.line){const k=key(s.line);if(!memo.has(k))memo.set(k,admissible(K,s));if(!memo.get(k))continue;if(!lines.has(k))lines.set(k,{line:s.line,words:[]});lines.get(k).words.push([a,b,c,d]);}
  else free.push([a,b,c,d]);
 }
 const ls=[...lines.values()];for(let i=0;i<ls.length;i++)for(let j=0;j<i;j++){const s=solve(ls[i].line,ls[j].line);if(s&&s.point&&admissible(K,s))points.set(key(s.point),s.point);}
 return {free,lines:ls,points:[...points.values()]};
}
function paletteGrade(z,p){
 const {K,t}=z,d=p[2],L=K.map(e=>evaluate(e,p)),M=new Set(L),rows=[];
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){const a=L[i],b=L[j],sum=a+b-2n*d*(1n-t*t),diff=t*(a-b);
  if((sum+diff)%2n||(sum-diff)%2n||!M.has((sum+diff)/2n)||!M.has((sum-diff)/2n))continue;
  const X=a-b,norm=8n*d*(a+b-2n*d),H=norm-X*X;if(!X)continue;
  const K16=new Set(L.map(h=>16n*d*h)),allowed=[X*X,H,norm].map(v=>K16.has(4n*v));
  rows.push({X,H,allowed});
 }
 const internal=rows.reduce((n,r)=>n+(r.allowed.every(Boolean)?4:r.allowed.some(Boolean)?2:1),0);
 if(internal<9)return {orbits:rows.length,internal,hit:false};
 const sites=rows.flatMap((r,k)=>[-1n,1n].flatMap(s=>[-1,1].map(e=>({...r,k,s,e})))),graph=sites.map(()=>[]);
 for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const a=sites[i],b=sites[j];
  if(a.k===b.k){graph[i][j]=a.allowed[a.s===b.s?1:a.e===b.e?0:2];continue;}
  const mean=(a.s*a.X-b.s*b.X)**2n+a.H+b.H;graph[i][j]=L.some(v=>(mean-16n*d*v)**2n===4n*a.H*b.H);
 }
 function visit(ids,n){if(n>=9)return true;for(let i=0;i<ids.length&&n+ids.length-i>=9;i++)if(visit(ids.slice(i+1).filter(w=>graph[w][ids[i]]),n+1))return true;return false;}
 return {orbits:rows.length,internal,hit:visit(sites.map((_,i)=>i),0)};
}
module.exports={f,add,sub,sc,key,norm,solve,charts,catalogue,admissible,evaluate,paletteGrade};
