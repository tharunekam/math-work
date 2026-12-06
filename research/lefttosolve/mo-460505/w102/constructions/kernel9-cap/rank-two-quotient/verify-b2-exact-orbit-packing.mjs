/* Independent exact B=2 orbit footprint replay. Node.js; no dependencies. */
function replayB2(){
 const rng=n=>Array.from({length:n},(_,i)=>i), F=rng(9), D=rng(3), T=[4,5,6,2], Q=[1,3], sq=[1,2,3,6];
 const mod=x=>(x%3+3)%3, pair=x=>[Math.floor(x/3),x%3], enc=(a,b)=>3*mod(a)+mod(b);
 const add=(x,y)=>enc(Math.floor(x/3)+Math.floor(y/3),x%3+y%3), sm=(x,a)=>enc(Math.floor(x/3)*a,(x%3)*a), sub=(x,y)=>add(x,sm(y,2));
 const mul=(x,y)=>{const [a,b]=pair(x),[c,d]=pair(y);return enc(a*c-b*d,a*d+b*c)};
 const inv=x=>F.find(y=>mul(x,y)===3), dir=x=>Math.min(x,sm(x,2)), sum=a=>a.reduce(add,0);
 const mask=a=>a.reduce((m,x)=>m|1<<x,0), points=m=>F.filter(x=>m>>x&1), pop=m=>{let n=0;while(m){m&=m-1;n++}return n};
 function comb(a,k){if(!k)return [[]];if(a.length<k)return [];return a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(y=>[x,...y]))}
 function perms(a){return a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(y=>[x,...y])):[[]]}
 function cross(arr){let out=[[]];for(const a of arr)out=out.flatMap(x=>a.map(y=>[...x,y]));return out}
 const shifts=Array.from({length:512},(_,m)=>F.map(c=>mask(points(m).map(a=>add(a,c)))));
 const canon=(r,s)=>{let v=Infinity;for(const c of F)v=Math.min(v,512*shifts[r][c]+shifts[s][c]);return v};
 // Derive forbidden exterior label sets from actual normalized vector triples.
 const forb=new Map();
 for(const t of T){
  let p=[];for(const h of F)for(const d of D)for(const u of F)p.push([h,d,u,9*d+add(h,mul(mul(u,u),inv(t)))]);
  let bad=new Set();
  for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++){
   const [h,d,u,x]=p[i],[k,e,v,y]=p[j], w=sm(add(u,v),2), a=sm(add(h,k),2), b=mod(-d-e), z=9*b+add(a,mul(mul(w,w),inv(t)));
   bad.add(mask([x,y,z]));
  }
  if([...bad].some(m=>pop(m)===1))throw Error("single orbit cap failed");
  forb.set(t,bad);
 }
 function cap(S,t,qs,H){
  const bad=forb.get(t);
  for(const a of comb(S,2)){
   const [x,y]=a,c=sub(x%9,y%9),d=Math.floor(x/9)-Math.floor(y/9);
   if(bad.has(mask(a))||(!d&&qs.includes(dir(c)))||(H>=0&&c===sm(H,d)))return false;
  }
  for(const a of comb(S,3))if(bad.has(mask(a)))return false;
  return true;
 }
 const patCache=new Map();
 function patterns(t,qs,C){
  const key=[t,qs.join("."),C].join("/");if(patCache.has(key))return patCache.get(key);
  let out=new Set();
  const insert=(R,S)=>out.add(D.map(d=>canon(mask(R.filter(x=>Math.floor(x/9)===d).map(x=>x%9)),mask(S.filter(x=>Math.floor(x/9)===d).map(x=>x%9)))).join(","));
  if(T.indexOf(t)<2){for(const S of comb(rng(27),2))if(cap(S,t,qs,-1))insert([],S)}
  else for(const B of F)if(![0,C,sm(C,2)].includes(B))for(const H of F){
   const R=D.flatMap(d=>D.map(j=>9*d+sum([sm(B,j),sm(C,j*j),sm(H,d)])));
   if(new Set(R).size!==9)throw Error("rank-one graph");
   for(const a of comb(R,3))if(cap(a,t,qs,H))for(const e of rng(27))if(!R.includes(e)){
    const S=[...a,e];if(cap(S,t,qs,H))insert(R,S);
   }
  }
  const vals=[...out].map(x=>x.split(",").map(Number));patCache.set(key,vals);return vals;
 }
 const triples=comb(F,3), shapeCache=new Map();
 function shapes(kind,C,s){
  const key=[kind,C,s].join(",");if(shapeCache.has(key))return shapeCache.get(key);
  let out=[];
  if(kind===2){
   for(const a of points(s)){const b=sub(a,C);if(!(s>>b&1))out.push([mask([a,b]),1<<a,2])}
  }else for(const a of triples){
   const m=mask(a),n=pop(m&s);
   if(kind===0){if(sum(a)===0&&dir(sub(a[0],a[1]))===dir(C)&&n<=1)out.push([m,0,n])}
   else if(sum(a)===sm(C,2)&&n<=2)out.push([m,0,n]);
  }
  shapeCache.set(key,out);return out;
 }
 const cellCache=new Map();
 function cell(p,w,ty){
  const key=[p,w,ty.map(x=>x.join("")).join(".")].join("/");if(cellCache.has(key))return cellCache.get(key);
  const r=p>>9,s=p&511,ss=points(s),out=new Set();
  function rec(i,used,degs,counts){
   if(degs.reduce((v,e)=>v+Math.floor((e+1)/3),0)>w)return;
   if(i===ty.length){out.add(counts.join(""));return}
   for(const [m,rep,n] of shapes(...ty[i],s)){
    if(used&m&~s)continue;
    rec(i+1,used|(m&~s),degs.map((e,j)=>e+(m>>ss[j]&1)+(rep>>ss[j]&1)),[...counts,n]);
   }
  }
  if(!w||s)rec(0,r&~s,ss.map(a=>r>>a&1),[]);
  const vals=[...out].map(x=>[...x].map(Number));cellCache.set(key,vals);return vals;
 }
 const chartCache=new Map();
 function chart(t,qs,W,ds,ty,C){
  const key=[t,qs.join("."),W.join(""),ds.join(""),ty.map(x=>x.join("")).join("."),C].join("/");
  if(chartCache.has(key))return chartCache.get(key);
  const rows=D.map(d=>rng(4).filter(i=>ds[i]===d)),tys=rows.map(a=>a.map(i=>ty[i])),out=new Set();
  for(const pat of patterns(t,qs,C)){
   let opts=pat.map((p,i)=>cell(p,W[i],tys[i]));if(opts.some(a=>!a.length))continue;
   for(const v of cross(opts)){
    let a=[0,0,0,0];rows.forEach((r,i)=>r.forEach((j,k)=>a[j]=v[i][k]));out.add(a.join(""));
   }
  }
  const vals=[...out].map(x=>[...x].map(Number));chartCache.set(key,vals);return vals;
 }
 const V=F.map(x=>{const [a,b]=pair(x);return [a,b,mod(a+b),mod(a-b)]});
 const profiles=[[[0,2,2],[0,2,2]],[[1,0,3],[2,1,1]],[[1,3,0],[2,1,1]],[[2,1,1],[1,0,3]],[[2,1,1],[1,3,0]]];
 let table=[],total=[0,0,0], survivors=[];
 for(const qs of [[1],[3],[1,3]])for(let pi=0;pi<5;pi++){
  const W=[[1,0,0],[1,0,0],...profiles[pi]],L=V.filter(v=>v.reduce((s,d,t)=>s+W[t][d],0)===5);
  if(L.length!==4)throw Error("pencil");
  let h=[0,0,0];
  for(const js of comb(rng(4),2)){
   const rs=rng(4).filter(i=>!js.includes(i)),target=rng(4).map(i=>js.includes(i)?3:4);
   for(const colors of cross([qs,qs]))for(const k of perms(sq))for(const reps of cross([rng(4),rng(4)])){
    h[0]++;
    const opts=[];
    for(let ti=0;ti<4;ti++){
     const t=T[ti],ty=[];
     js.forEach((i,j)=>ty[i]=[0,colors[j]]);
     rs.forEach((i,j)=>ty[i]=[reps[j]===ti?2:1,mul(k[j],inv(t))]);
     const o=chart(t,qs,W[ti],L.map(v=>v[ti]),ty,ti<2?0:mul(k[ti],inv(t)));
     if(!o.length)break;opts.push(o);
    }
    if(opts.length!==4)continue;h[1]++;
    let dp=["0000"];
    for(const o of opts){
     let next=new Set();
     for(const a of dp)for(const b of o){const c=b.map((x,i)=>x+Number(a[i]));if(c.every((x,i)=>x<=target[i]))next.add(c.join(""))}
     dp=[...next];if(!dp.length)break;
    }
    if(dp.includes(target.join(""))){h[2]++;survivors.push([qs,pi,js,colors,k.slice(0,2),reps,k.slice(2)])}
   }
  }
  table.push([qs,pi,h]);total=total.map((x,i)=>x+h[i]);
 }
 if(total.join(",")!=="69120,30624,29024")throw Error(JSON.stringify({table,total}));
 return {table,total,survivorCount:survivors.length,cacheSizes:[patCache.size,shapeCache.size,cellCache.size,chartCache.size]};
}
console.log(JSON.stringify(replayB2()));
