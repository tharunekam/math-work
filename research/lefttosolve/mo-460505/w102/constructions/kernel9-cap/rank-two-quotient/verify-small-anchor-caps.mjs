/* Exact normalized small-chart anchor cap census from actual F3 vectors. */
function smallAnchorReplay(){
 const F=Array.from({length:9},(_,i)=>i),D=[0,1,2],T=[4,5,6,2],L=Array.from({length:27},(_,i)=>i);
 const mod=x=>(x%3+3)%3,enc=(a,b)=>3*mod(a)+mod(b),xy=a=>[Math.floor(a/3),a%3],add=(a,b)=>enc(Math.floor(a/3)+Math.floor(b/3),a%3+b%3),sm=(a,k)=>enc(Math.floor(a/3)*k,a%3*k),sub=(a,b)=>add(a,sm(b,2));
 const mul=(a,b)=>{let [x,y]=xy(a),[u,v]=xy(b);return enc(x*u-y*v,x*v+y*u)};
 const inv=a=>F.find(b=>mul(a,b)===3),sq=a=>mul(a,a),mask=a=>a.reduce((s,x)=>s|1<<x,0),dir=a=>Math.min(a,sm(a,2));
 const pop=m=>{let n=0;while(m){m&=m-1;n++}return n};
 const assert=(a,b)=>{if(!a)throw Error(b)};
 function comb(a,k){if(k===0)return [[]];if(a.length<k)return [];return a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(y=>[x,...y]))}
 // All actual normalized vectors in the four charts; labels are obtained from their orbit invariant.
 const V=T.map(t=>F.flatMap(h=>D.flatMap(r=>F.map(u=>[h,r,u,9*r+add(h,mul(sq(u),inv(t)))]))));
 const forbidden=[];
 for(let a=0;a<4;a++){
  let bad=new Set();
  for(let i=0;i<V[a].length;i++)for(let j=i+1;j<V[a].length;j++){
   const [h,r,u,x]=V[a][i],[k,s,v,y]=V[a][j],w=sm(add(u,v),2),d=mod(-r-s),z=9*d+add(sm(add(h,k),2),mul(sq(w),inv(T[a])));
   bad.add(mask([x,y,z]));
  }
  assert(![...bad].some(x=>pop(x)===1),"single label forbidden");
  forbidden.push(bad);
 }
 // For three distinct charts, enumerate x+y and x-y using actual vectors,
 // normalize their t coordinate, and store each forbidden third-label bit.
 const cross=new Map();
 for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)for(const sign of [1,2]){
  const raw=add(T[a],sm(T[b],sign)),c=T.findIndex(t=>t===raw||sm(t,2)===raw);
  if(c<=b)continue;
  const factor=raw===T[c]?1:2,arr=new Int32Array(27*27);
  for(const [h,r,u,x] of V[a])for(const [k,s,v,y] of V[b]){
   const zH=sm(add(h,sm(k,sign)),factor),zR=mod(factor*(r+sign*s)),zU=sm(add(u,sm(v,sign)),factor),z=9*zR+add(zH,mul(sq(zU),inv(T[c])));
   arr[27*x+y]|=1<<z;
  }
  cross.set(`${a}${b}${c}`,arr);
 }
 assert(cross.size===4,"chart triple coverage");
 function forbid(a,b,c,A,B){
  const arr=cross.get(`${a}${b}${c}`);let m=0;
  for(const x of A)for(const y of B)m|=arr[27*x+y];
  return m;
 }
 function cap(a,S){for(const k of [2,3])for(const v of comb(S,k))if(forbidden[a].has(mask(v)))return false;return true}
 const small=[0,1].map(a=>L.slice(1).filter(x=>cap(a,[0,x])));
 const large=[2,3].map(a=>comb(L,4).filter(S=>cap(a,S)).map(S=>[S,mask(S)]));
 assert(small.every(a=>a.length===22)&&large.every(a=>a.length===1458),"local cap counts");
 let anchors=[],normalized=[],all=0;
 for(const a of small[0])for(const b of small[1]){
  const S0=[0,a],S1=[0,b],m2=forbid(0,1,2,S0,S1),m3=forbid(0,1,3,S0,S1);
  const A=large[0].filter(x=>!(x[1]&m2)),B=large[1].filter(x=>!(x[1]&m3));
  let n=0;
  for(const [S2] of A){
   const f=m3|forbid(0,2,3,S0,S2)|forbid(1,2,3,S1,S2);
   for(const [S3,m] of B){
    if(m&f)continue;n++;
    if(a%9===0&&b%9===0){
     // Full canonical shape after the common slope is sheared away.
     const cs=S=>[...new Set(S.map(x=>x%9))].sort((x,y)=>x-y).join("");
     const c2=cs(S2),c3=cs(S3);
     assert((c2==="48"&&c3==="57")||(c2==="57"&&c3==="48"),"large c shape");
     assert([S2,S3].every(S=>[...new Set(S.map(x=>x%9))].every(c=>S.filter(x=>x%9===c).length===2)),"two r cells per c");
     let slopes=511;
     for(const S of [S0,S1,S2,S3])for(const [x,y] of comb(S,2)){
      const d=mod(Math.floor(x/9)-Math.floor(y/9));if(d)slopes&=~(1<<sm(sub(x%9,y%9),d));
     }
     assert(slopes===mask([1,2,3,6]),"allowed H slopes");
     normalized.push([S0,S1,S2,S3]);
    }
   }
  }
  if(n){anchors.push([a,b,n]);all+=n;assert(Math.floor(a/9)!==0&&Math.floor(b/9)!==0&&sm(a%9,Math.floor(a/9))===sm(b%9,Math.floor(b/9)),"anchor slope");}
 }
 assert(anchors.length===36&&anchors.every(x=>x[2]===162)&&normalized.length===648&&all===5832,"global cap count");
 return {localSmall:small.map(a=>a.length),localLarge:large.map(a=>a.length),anchoredPairs:484,feasibleAnchors:anchors.length,perAnchor:162,anchoredCaps:all,normalizedCaps:normalized.length,allowedSlopes:[1,2,3,6],catalogue:normalized};
}
console.log(JSON.stringify(smallAnchorReplay()));
