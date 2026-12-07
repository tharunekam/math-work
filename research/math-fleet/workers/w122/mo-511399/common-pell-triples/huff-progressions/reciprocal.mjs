import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
const root=n=>{if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}};
function spf(B){const a=new Uint32Array(B+1);for(let p=2;p*p<=B;p++)if(!a[p])for(let n=p*p;n<=B;n+=p)if(!a[n])a[n]=p;return a;}
function factors(n,a){const f=[];while(n>1){const p=a[n]||n;let j=0;while(n%p===0){j++;n/=p;}f.push([p,j]);}return f;}
function charts(K,V,rows){K=BigInt(K);V=BigInt(V);const zs=[...new Set(rows.flatMap(([k,l,n,w])=>[K+BigInt(l)*BigInt(w),K+BigInt(k)*BigInt(w)]))].sort((a,b)=>a<b?-1:a>b?1:0);
 const models=[];for(const O of zs){const gaps=[O,O-K,O-K-V];assert(gaps.every(x=>x>0n));const slope=gaps.reduce((a,b)=>a/gcd(a,b)*b,1n),abc=gaps.map(z=>slope/z),marks=[];
 for(const dest of zs){if(dest<=O||(dest-O)%slope)continue;const x=(dest-O)/slope,y2=abc.reduce((r,c)=>r*(1n+c*x),1n),y=root(y2);assert.equal(y*y,y2);marks.push([String(x),String(y)]);}
 if(marks.length)models.push({origin:String(O),abc:abc.map(String),marks});}return models;}
function fixedK(K,f,minimum=2,literal=false){
 const small=[1],ds=[1];for(const [p,e]of f){const u=small.length,v=ds.length;let z=1;for(let j=1;j<=2*e;j++){z*=p;if(z>K)break;for(let i=0;j<=e&&i<u;i++){const d=small[i]*z;if(d*d<=K)small.push(d);}for(let i=0;i<v;i++){const d=ds[i]*z;if(d<K)ds.push(d);}}}
 const map=new Map;let visits=0,incidences=0;for(const k of small){const l=K/k,t=k+l,nmax=Math.floor((K-1)/t);
 function save(n,w){assert(Number.isSafeInteger(K*n));assert.equal((K-t*n)*w,K*n);assert(0<n&&n<k&&n<w);const V=Number.isSafeInteger(n*w)?n*w:BigInt(n)*BigInt(w);let rows=map.get(V);if(!rows)map.set(V,rows=[]);rows.push([k,l,n,w]);incidences++;}
 if(!literal&&nmax<=ds.length){for(let n=1;n<=nmax;n++){visits++;const u=K*n,e=K-t*n;if(u%e===0)save(n,u/e);}}
 else for(const e of ds){visits++;if(e>=K||(K-e)%t)continue;const n=(K-e)/t,u=K*n;if(u%e===0)save(n,u/e);}
 }
 const rich=[],marks=[],hist={};for(const [V,rows]of map){const proper=rows.filter(x=>x[0]<x[1]).length;hist[proper]=(hist[proper]||0)+1;
 if(proper>=6)rich.push({K,V:String(V),rows});if(rows.length>=minimum)for(const z of charts(K,V,rows))if(z.marks.length>=2)marks.push({K,V:String(V),...z});}
 return {K,factorPairs:small.length,visits,systems:map.size,incidences,hist,rich,marks};}
function range(first,last,literal=false){const sp=spf(last),s={first,last,factorPairs:0,visits:0,systems:0,incidences:0,hist:{},rich:[],marks:[]};for(let K=first;K<=last;K++){const z=fixedK(K,factors(K,sp),2,literal);for(const k of ['factorPairs','visits','systems','incidences'])s[k]+=z[k];for(const [key,n]of Object.entries(z.hist))s.hist[key]=(s.hist[key]||0)+n;s.rich.push(...z.rich);s.marks.push(...z.marks);}return s;}
function smooth(){const ps=[2,3,5,7,11,13,17,19,23,29,31],out=[];function rec(i,n,f,t,emax){if(n>=5000000&&t>=300)out.push([n,f,t]);if(i>=ps.length)return;const p=ps[i];let m=n;for(let e=1;e<=emax;e++){m*=p;if(m>1e10)break;rec(i+1,m,[...f,[p,e]],t*(e+1),e);}}rec(0,1,[],1,34);return out.sort((a,b)=>b[2]-a[2]||a[0]-b[0]);}
function gcdFront(first,last){const sp=spf(last),out={first,last,active:0,compared:0,max:0,matches:[]};for(let G=first;G<=last;G++){
  const signed=[[1,1,1,1]];for(const [p,e]of factors(G,sp)){const m=signed.length;let w=1;for(let j=1;j<=e;j++){w*=p;for(let i=0;i<m;i++){const [a,b,k,t]=signed[i],kk=k*(j%2?p:1),ss=t*p**Math.floor(j/2);signed.push([a*w,b,kk,ss],[a,b*w,kk,ss]);}}}
  const g=new Map;for(const [u,v,k,t]of signed){if(u<=v)continue;let z=g.get(k);if(!z)g.set(k,z=[]);z.push([u,v,t]);}const sets=[...g].filter(([k,a])=>a.length>=6);if(sets.length)out.active++;
  for(const[ka,as]of sets)for(const[kb,bs]of sets){const seen=new Map;for(const [u,v,t]of as)for(const[r,s,e]of bs){const n=t*(r-s),d=e*(u+v),g=gcd(n,d),key=(n/g)+'/'+(d/g);seen.set(key,(seen.get(key)||0)+1);out.compared++;}
   for(const [ratio,count]of seen){out.max=Math.max(out.max,count);if(count<6)continue;const [a,b]=ratio.split('/').map(BigInt),rows=[];for(const[u,v,t]of as)for(const[r,s,e]of bs)if(BigInt(t*(r-s))*b===BigInt(e*(u+v))*a)rows.push([u,v,r,s]);assert.equal(rows.length,count);out.matches.push({G,ka,kb,ratio,rows});}
  }}return out;}
function realize(row){const{ka,kb,ratio,rows}=row,[r,s]=ratio.split('/').map(BigInt),a0=BigInt(ka)*r,b0=BigInt(kb)*s,g=gcd(a0,b0),a=a0/g,b=b0/g;const lcm=(a,b)=>a/gcd(a,b)*b;
 const rr=rows.map(z=>z.map(BigInt)),ds=rr.map(([u,v,r,s])=>[root(u*v/BigInt(ka)),root(r*s/BigInt(kb))]);let T=1n;
 for(const[d,e]of ds)T=lcm(T,lcm(d/gcd(d,b),e/gcd(e,a)));const K=BigInt(ka)*(b*T)**2n,V=BigInt(kb)*(a*T)**2n;
 const pairs=rr.map(([u,v,r,s],i)=>{const[d,e]=ds[i],k=b*T/d*v,l=b*T/d*u,n=a*T/e*s,w=a*T/e*r;assert(k*l===K&&n*w===V&&K*(w-n)===V*(k+l));return[k,l,n,w];});return{K:String(K),V:String(V),G:String(gcd(K,V)),charts:charts(K,V,pairs)};}
export {range,smooth,fixedK,gcdFront,realize,charts};
