'use strict';
const lin=(n,t=0)=>[n,t],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],sc=(a,s)=>[a[0]*s,a[1]*s],key=a=>a.join(','),dedup=a=>[...new Map(a.map(x=>[key(x),x])).values()];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),fraction=(a,b)=>{const g=gcd(a,b)*Math.sign(b);return [a/g,b/g]};
function seedCharts(){
 const old=[4,16,36].map(a=>lin(a)),out=[];
 for(const i of [0,1])for(const R of [1,4,9]){
   const spokes=[0,1,2,3].map(j=>lin(4*(R+j*j-i*i),-8*(j-i)));
   out.push({kind:'circle',i,R,K:dedup([...old,...spokes]),x:lin(0,48),s0:sc(spokes[0],6)});
 }
 for(const m of [1,2]){
   const spokes=[0,1,2,3].map(j=>lin((2*j-m)**2,1));
   out.push({kind:'midpoint',m,K:dedup([...old,...spokes]),x:lin(24*m),s0:sc(spokes[0],6)});
 }
 if(out.some(s=>s.K.length!==6))throw Error('incorrect seed size');
 return out;
}
function possible(chart){
 const rows=new Map(),K=chart.K;
 function addPoint(X,i,A){
   if(X[0]===72&&X[1]===0)return;
   const L=[0,1,2,3].map(k=>sub(add(sc(A,6),lin(24*(k*k-i*i))),sc(X,k-i)));
   const row={X,L};rows.set(key(X)+'|'+key(L[0]),row);
 }
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
   for(const a of K)for(const b of K)addPoint(sc(add(sub(a,b),lin(4*(j*j-i*i))),6/(j-i)),i,a);
   for(let k=0;k<4;k++)for(const a of K)addPoint(lin(24*(i+j)),k,a);
 }
 return [...rows.values()];
}
function supports(chart,points){
 const K=chart.K.map(v=>sc(v,6)),values=dedup([...K,...points.flatMap(p=>p.L)]),xs=dedup([...points.map(v=>v.X),lin(72)]);
 const roots=new Set();
 for(const A of [values,xs])for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){
  const g=sub(A[i],A[j]);if(g[1])roots.add(key(fraction(-g[0],g[1])));
 }
 return [...roots].map(r=>r.split(',').map(Number));
}
function profiles(chart,points,t){
 const value=t?(a=>a[0]*t[1]+a[1]*t[0]):key;
 const K=chart.K.map(v=>value(sc(v,6))),known=new Set(K);
 if(known.size!==6||t&&K.some(v=>v<=0))return null;
 if(t){const X=value(chart.x),s0=value(chart.s0);if(96*s0*t[1]-X*X<=0)return null;}
 const singles=new Map(),pairs=new Map(),pts=new Map(),free=[];
 for(const p of points){
   const X=value(p.X),v=p.L.map(value),id=X+'|'+v[0];
   if(t&&(X===72*t[1]||96*v[0]*t[1]-X*X<=0)||pts.has(id))continue;
   const extra=[...new Set(v.filter(s=>!known.has(s)))].sort();if(extra.length>2)continue;
   const r={X,v,extra,p};pts.set(id,r);
   if(extra.length===0)free.push(r);
   else if(extra.length===1){const k=extra[0];if(!singles.has(k))singles.set(k,[]);singles.get(k).push(r);}
   else{const k=extra.join('|');if(!pairs.has(k))pairs.set(k,{extra,rows:[]});pairs.get(k).rows.push(r);}
 }
 let cap=free.length,palettes=[];
 function test(extra,rows){
  const n=free.length+rows.length+extra.reduce((r,k)=>r+(singles.get(k)?.length??0),0);
  cap=Math.max(cap,n);if(n>=5)palettes.push({extra,n});
 }
 test([],[]);
 for(const k of singles.keys())test([k],[]);
 const lone=[...singles.keys()];for(let i=0;i<lone.length;i++)for(let j=0;j<i;j++){
  const extra=[lone[i],lone[j]].sort(),key=extra.join('|');if(!pairs.has(key))test(extra,[]);
 }
 for(const {extra,rows}of pairs.values())test(extra,rows);
 return {cap,palettes,free,singles,pairs,K};
}
module.exports={lin,add,sub,sc,key,dedup,fraction,seedCharts,possible,supports,profiles};
