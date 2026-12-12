function main(){
 const L=10, L2=L*L;let seed=0x57571212;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 const d2=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 const cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
 function hull(A){const a=A.slice().sort((p,q)=>p[0]-q[0]||p[1]-q[1]); const half=(a)=>{let h=[];for(let p of a){while(h.length>1&&cross(h.at(-2),h.at(-1),p)<=0)h.pop();h.push(p)}return h.slice(0,-1)};return half(a).concat(half(a.slice().reverse()))}
 function inside(H,p){return H.length>=3&&H.every((x,i)=>cross(x,H[(i+1)%H.length],p)>0)}
 function match(B,q,mask){let m=Array(q).fill(-1);function aug(a,v){for(let b of B[a])if(!v[b]){v[b]=1;if(m[b]<0||aug(m[b],v)){m[b]=a;return true}}return false}let k=0;for(let a=0;a<B.length;a++)if(!(mask>>a&1)&&aug(a,Array(q).fill(0)))k++;return [k,m]}
 function on(a,b,c){return cross(a,b,c)===0&&c.every((v,i)=>v>=Math.min(a[i],b[i])&&v<=Math.max(a[i],b[i]))}
 function intersects(a,b,c,d){let x=cross(a,b,c),y=cross(a,b,d),z=cross(c,d,a),w=cross(c,d,b);return (x*y<0&&z*w<0)||on(a,b,c)||on(a,b,d)||on(c,d,a)||on(c,d,b)}
 function assert(v,msg){if(!v)throw Error(msg)}
 let stats={systems:0,diameter_lines:0,cover_subsets:0,conflict_edge_pairs:0,necessary_condition_systems:0,near_full_systems:0,source_pair_checks:0,component_checks:0,improving_systems:0,strip_certificate_systems:0,omega_certificate_systems:0};
 function check(A,Q){
  let n=A.length,q=Q.length,s=n-q;let D2=Math.max(...A.flatMap(a=>A.map(b=>d2(a,b))));
  let G=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(d2(A[i],A[j])===D2)G.push([i,j]);
  let B=A.map(a=>Q.map((x,i)=>d2(a,x)<L2?i:-1).filter(i=>i>=0));let [nu,m]=match(B,q,0),delta=q-nu;
  let partner=Array(n).fill(-1);m.forEach((a,j)=>{if(a>=0)partner[a]=j});let U=partner.map((j,i)=>j<0?i:-1).filter(i=>i>=0),P=B.map((bs,a)=>bs.map(j=>m[j]).filter(b=>b>=0&&b!==a));
  let lambda=n,maximum=0;for(let mask=0;mask<1<<n;mask++){if(!G.every(([a,b])=>(mask>>a&1)||(mask>>b&1)))continue;stats.cover_subsets++;let cnt=0,free=Array(q).fill(true);for(let a=0;a<n;a++)if(!(mask>>a&1)){cnt++;for(let j of B[a])free[j]=false}maximum=Math.max(maximum,cnt+free.filter(Boolean).length);let cost=n-cnt+match(B,q,mask)[0]-nu;lambda=Math.min(lambda,cost)}
  assert(maximum===n+delta-lambda,"mixed maximum");stats.systems++;if(maximum>=n)stats.improving_systems++;
  let es=B.flatMap((bs,a)=>bs.map(j=>[a,j]));for(let i=0;i<es.length;i++)for(let k=i+1;k<es.length;k++){let [a,b]=es[i],[c,d]=es[k];if(a===c||b===d)continue;stats.conflict_edge_pairs++;assert(!intersects(A[a],Q[b],A[c],Q[d]),"crossing conflict edges")}
  for(let [x,y] of G){stats.diameter_lines++;let sign=A.map(a=>cross(A[x],A[y],a));let plus=A.map((_,a)=>a).filter(a=>a!==x&&a!==y&&sign[a]>=0),minus=A.map((_,a)=>a).filter(a=>a!==x&&a!==y&&sign[a]<0);let sp=new Set(plus),sm=new Set(minus);
   assert(G.every(([a,b])=>!(sp.has(a)&&sp.has(b))&&!(sm.has(a)&&sm.has(b))),"diameter-free halves");
   let strip=Q.filter(z=>cross(A[x],A[y],z)**2<L2*D2).length;
   let omega=Q.filter(z=>plus.some(a=>d2(A[a],z)<L2)&&minus.some(a=>d2(A[a],z)<L2)).length;
   assert(2*lambda<=U.length+strip+2,"strip bound");assert(2*lambda<=U.length+omega+4,"overlap bound");
   if(delta>=s+strip+1){stats.strip_certificate_systems++;assert(maximum>=n,"strip replacement")}
   if(delta>=s+omega+3){stats.omega_certificate_systems++;assert(maximum>=n,"omega replacement")}
  }
  if(lambda<=delta||s<1)return;
  stats.necessary_condition_systems++;
  function reach(u){let R=new Set([u]),stack=[u];while(stack.length){let a=stack.pop();for(let b of P[a])if(!R.has(b)){R.add(b);stack.push(b)}}return R}
  let reaches=U.map(reach),R=new Set(reaches.flatMap(x=>[...x])),components=[];while(R.size){let a=R.values().next().value,C=new Set([a]),stack=[a];R.delete(a);while(stack.length){let v=stack.pop();for(let w of [...P[v],...P.map((bs,i)=>bs.includes(v)?i:-1).filter(i=>i>=0)])if(R.has(w)){R.delete(w);C.add(w);stack.push(w)}}components.push(C)}
  let large=components.filter(C=>U.filter(u=>C.has(u)).length>=s);
  stats.component_checks+=components.length;assert(large.length<=1,"two large Hall components");
  for(let C of large)assert(G.some(([a,b])=>C.has(a)&&C.has(b)),"large Hall component missing diameter");
  if(s===1){stats.near_full_systems++;assert(components.length===1,"not connected");for(let i=0;i<reaches.length;i++){assert(G.some(([a,b])=>reaches[i].has(a)&&reaches[i].has(b)),"source missing diameter");for(let j=i+1;j<reaches.length;j++){stats.source_pair_checks++;assert([...reaches[i]].some(a=>reaches[j].has(a)),"disjoint reaches")}}}
 }
 for(let t=0;t<3000;t++){let A=[],n=4+rnd(5);for(let tries=0;tries<500&&A.length<n;tries++){let p=[rnd(61),rnd(61)];if(A.every(a=>d2(a,p)>=L2))A.push(p)}let H=hull(A);if(A.length!==n||H.length<3)continue;let Q=[],want=t%2===0?n-1:rnd(n+1);for(let tries=0;tries<600&&Q.length<want;tries++){let p=[rnd(61),rnd(61)];if(inside(H,p)&&Q.every(q=>d2(p,q)>=L2))Q.push(p)}check(A,Q)}
 // Explicit symmetric hulls with tied diameters and phase-shifted candidates.
 for(let t=0;t<500;t++){let A=[[0,0],[30,0],[0,30],[30,30],[15,15]];if(t%2===0)A.push([15,0],[15,30]);let Q=[],want=A.length-1;for(let tries=0;tries<500&&Q.length<want;tries++){let p=[1+rnd(29),1+rnd(29)];if(Q.every(q=>d2(q,p)>=L2))Q.push(p)}check(A,Q)}
 return {seed_initial:"0x57571212",arithmetic:"exact integers; all intermediate magnitudes below 2^53",command:"node diameter-line-transport-check.js",...stats,exit_code:0};
}
console.log(JSON.stringify(main(),null,2));
