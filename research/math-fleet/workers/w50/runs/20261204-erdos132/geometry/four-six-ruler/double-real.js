'use strict';
const B=require('./observer-bank.js'),P=B.P,{int,plus,neg,minus,times,frac,over,radical,isolates}=require('../six-higher-model-nine-real-census.js'),{square,divide,dist}=require('../six-higher-model-one-real-intervals.js');
const zero=v=>v[0]<=0n&&v[1]>=0n,sc=(v,k)=>k>=0n?[k*v[0],k*v[1]]:[k*v[1],k*v[0]],ratio=(a,b)=>b[0]>0n?divide(a,b):neg(divide(a,neg(b)));
function realBank(){
 const cache=new Map(),tests=new Map(),pre=new Map();
 function roots(input){let p=P.primitiveZ(input);if(p.length<2)return [];const g=P.gcdZ(p,p.slice(1).map((v,i)=>v*BigInt(i+1)));if(g.length>1)p=P.divZ(p,g);
  for(const f of [[0n,1n],[-1n,1n]]){const q=P.divZ(p,f);if(q)p=q;}if(p.length<2)return [];
  const k=p.join();if(cache.has(k))return cache.get(k);const M=2n+p.slice(0,-1).reduce((a,v)=>{const b=P.biabs(v)/p.at(-1);return a>b?a:b;},0n),q=p.map((v,i)=>v*M**BigInt(i));
  const L=isolates(q).map(s=>({I:sc(s,M),p,k}));for(const r of L)r.all=L;cache.set(k,L);return L;
 }
 function affine(u,v,l){const [a,b,c]=l;if(!zero(plus(int(a),plus(sc(u.I,b),sc(v.I,c)))))return false;
  if(!c)return !!b&&P.atZ(u.p,-a/b)===0n&&(-a)%b===0n&&over(u.I,int(-a/b))||testUnivariate(u,[a,b]);
  if(!b)return testUnivariate(v,[a,c]);
  const id=[u.k,v.k,l].join('|');let z=pre.get(id);if(!z){let F=[],pow=1n;for(let i=v.p.length-1;i>=0;i--){F=P.diffZ(P.prodZ(F,[-a,-b]),[-v.p[i]*pow]);pow*=c;}
   const g=P.gcdZ(F,u.p);z=roots(g);pre.set(id,z);}
  if(!z.some(s=>over(s.I,u.I)&&u.all.filter(h=>over(s.I,h.I)).length===1))return false;
  const predicted=ratio(neg(plus(int(a),sc(u.I,b))),int(c)),possible=v.all.filter(h=>over(h.I,predicted));return possible.length===1&&possible[0]===v;
 }
 function testUnivariate(u,p){const k=u.k+'|'+p.join();if(!tests.has(k))tests.set(k,roots(P.gcdZ(u.p,p)));return tests.get(k).some(s=>over(s.I,u.I)&&u.all.filter(q=>over(q.I,s.I)).length===1);}
 return {roots,affine};
}
function guards(){const P=[[0n,0n,0n],[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]],g=[],l=new Map();
 const sub=(a,b)=>a.map((v,i)=>v-b[i]);function add(v){if(v[1]||v[2])l.set(v.join(),v);}
 for(let i=0;i<4;i++)for(let j=0;j<i;j++){const d=sub(P[i],P[j]);add(d);for(const f of g){add(sub(d,f));add(sub(d,f.map(x=>-x)));}g.push(d);}return [...l.values()];}
function at(p,u,v){let z=int(0);const rows=B.decode(p);for(let j=rows.length-1;j>=0;j--){let a=int(0);for(let i=rows[j].length-1;i>=0;i--)a=plus(times(a,u),int(rows[j][i]));z=plus(times(z,v),a);}return z;}
function physical(src,r,U,V){
 const u=U.I,v=V.I,labels=src.forms,first=src.rows[r.i],other=src.rows[r.j],indices=[0,1,2,3,4,5,...first.e],cache=new Map();
 const val=i=>{if(cache.has(i))return cache.get(i);const a=labels[i],d=at(a.d,u,v);if(zero(d))throw Error('unseparated pin denominator');const b=ratio(at(a.n,u,v),d);cache.set(i,b);return b;};
 const K=indices.map(val),otherTags=r.h?other.e.slice().reverse():other.e;if(K.some(a=>a[1]<=0n)||!over(K[6],val(otherTags[0]))||!over(K[7],val(otherTags[1])))return {feasible:false,n:0,hit:false};
 const sites=[],uv=[u,v];let weight=0;
 for(let i=0;i<8;i++)for(let j=0;j<8;j++){const x=frac(plus(int(1),minus(K[i],K[j])),2n),h=minus(K[i],square(x));if(h[1]<=0n)continue;
  if(uv.some(p=>!K.some(k=>over(k,plus(K[i],minus(square(p),sc(times(p,x),2n)))))))continue;
  weight+=K.some(k=>over(k,sc(h,4n)))?2:1;const y=radical(h);sites.push([x,y],[x,neg(y)]);
 }
 if(weight<13)return {feasible:true,n:sites.length,hit:false};
 const adj=sites.map(()=>[]);for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const d=dist(sites[i],sites[j]);adj[i][j]=K.some(k=>over(k,d));}
 function visit(s,n){if(n>=13)return true;for(let j=0;j<s.length&&n+s.length-j>=13;j++)if(visit(s.slice(j+1).filter(k=>adj[k][s[j]]),n+1))return true;return false;}
 return {feasible:true,n:sites.length,hit:visit(sites.map((_,i)=>i),0)};
}
function batch(src,data,R=realBank()){const H=guards(),stats={products:0,goodShape:0,feasible:0,maxSigned:0},hits=[];
 for(const q of data.rows){if(!q.u.length||!q.v.length)continue;const xs=R.roots(q.u.map(BigInt)),ys=R.roots(q.v.map(BigInt));for(const [i,u]of xs.entries())for(const [j,v]of ys.entries()){stats.products++;if(H.some(l=>R.affine(u,v,l)))continue;stats.goodShape++;
  const z=physical(src,q,u,v);if(z.feasible)stats.feasible++;stats.maxSigned=Math.max(stats.maxSigned,z.n);if(z.hit)hits.push({k:q.k,h:q.h,i,j,upper:z.n});}}
 return {start:data.start,end:data.end,stats,hits};}
module.exports={realBank,guards,at,physical,batch};