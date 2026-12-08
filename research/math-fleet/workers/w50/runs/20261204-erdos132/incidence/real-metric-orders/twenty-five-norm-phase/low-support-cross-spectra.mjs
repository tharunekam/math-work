import {readFileSync} from "node:fs";
const parsed=new Map();
for(const line of readFileSync(process.argv[2],"utf8").split(/\r?\n/)){
 if(!line.startsWith("profile "))continue;
 const [_,tt,ss,sh]=line.split(" "),t=Number(tt),s=Number(ss);
 if(s>14)throw Error("this low-support verifier covers at most fourteen occupied digits");
 if(!parsed.has(t))parsed.set(t,new Map());const m=parsed.get(t);if(!m.has(s))m.set(s,[]);
 m.get(s).push(sh.split(",").map(Number));
}
const input=[...parsed].map(([t,m])=>({t,modes:[{raw:[...m]}]}));
const maxSupport=Math.max(2,...[...parsed.values()].flatMap(v=>[...v.keys()]));
// Lower bounds from non-diameter distance graphs on the marked endpoints.
const V=Array.from({length:25},(_,i)=>i),mod=x=>(x%5+5)%5,pack=(x,y)=>mod(x)+5*mod(y);
const bits=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
const maps=[],neigh=V.map(()=>new Int32Array(5));
for(const a of V)for(const b of V)if(b!==a)neigh[a][mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2)]|=1<<b;
for(const shift of V)for(const scale of V.slice(1))for(const sign of [1,-1]){
 const p=V.map(i=>{const x=i%5,y=sign*(i/5|0),u=scale%5,v=scale/5|0;
  return 1<<pack(shift%5+x*u-2*y*v,(shift/5|0)+x*v+y*u);});
 const table=new Int32Array(5*32);
 for(let g=0;g<5;g++)for(let m=1;m<32;m++){
  const bit=m&-m;table[g*32+m]=table[g*32+(m^bit)]|p[5*g+31-Math.clz32(bit)];
 }
 maps.push(table);
}

const pop=bits,all=Array.from({length:maxSupport+1},()=>[]),seen=new Uint8Array(1<<22);
for(let mask=3;mask<1<<25;mask+=4){
 const s=pop(mask);if(s>maxSupport||seen[mask>>>3]&(1<<(mask&7)))continue;
 for(const p of maps){const x=p[mask&31]|p[32+(mask>>>5&31)]|p[64+(mask>>>10&31)]|p[96+(mask>>>15&31)]|p[128+(mask>>>20)];seen[x>>>3]|=1<<(x&7);}
 all[s].push(V.filter(z=>mask&(1<<z)));
}
const norm=(a,b)=>mod((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2),negAt=(v,w)=>pack(2*(v%5)-w%5,2*(v/5|0)-(w/5|0));
const two=n=>n*(n-1)/2,forks=(size,e)=>{const a=Math.floor(e/size),r=e-a*size;return (size-r)*two(a)+r*two(a+1);};
const cache=new Map();
function biclique(a,b,ab,ba){if(!a||!b)return 0;const key=[a,b,ab,ba].join();if(cache.has(key))return cache.get(key);
 let low=0,hi=a*b;while(low<hi){const k=Math.floor((low+hi+1)/2);if(forks(a,k)<=ab&&forks(b,k)<=ba)low=k;else hi=k-1;}cache.set(key,low);return low;
}
const tagCache=new Map();
function tagVectors(k){
 if(tagCache.has(k))return tagCache.get(k);
 const out=new Map(),n=[0,0,0,0,0];
 function go(i,left){if(i===4){n[i]=left;const p=[0,1,2].map(j=>n.reduce((s,a,k)=>s+a*n[(k+j)%5],0));out.set(p.join(),p);return;}
  for(let u=0;u<=left;u++){n[i]=u;go(i+1,left-u);}
 }go(0,k);const v=[...out.values()];tagCache.set(k,v);return v;
}

function classify(U,w,t,initialRare){
 const s=U.length,n=s+t,W=[0,0,0,0,0],lo=[0,0,0,0,0],maxPair=[0,0,0,0,0],star=[0,0,0,0,0],Z=Array.from({length:s},()=>Array.from({length:5},()=>[]));
 for(let i=0;i<s;i++)for(let j=0;j<i;j++){
  const h=norm(U[i],U[j]),a=w[i],b=w[j];W[h]+=a*b;
  const L=Math.min(a,b)>=2?Math.max(Math.ceil(Math.sqrt(Math.max(a,b))),a>=4&&b>=4?3:0):1;
  lo[h]=Math.max(lo[h],L);maxPair[h]+=biclique(a,b,two(b),two(a));Z[i][h].push(j);Z[j][h].push(i);
 }
 if(w.includes(4)&&Math.max(...w)===4){
  const E=w.reduce((v,m)=>v+two(m),0),short=w.reduce((v,m)=>v+[0,0,1,3,5][m],0);
  if(E<2*(n+1)+1&&short===n+1){
   // At zero slack all three-site digits are short equilateral triangles, and
   // all four-site digits are the five-short-edge diameter rhombus.
   for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(w[i]>=3&&w[j]>=3){
    const h=norm(U[i],U[j]),needed=4+Number(w[i]===4)+Number(w[j]===4);
    if(W[h]<(n+1)*needed)return true;
   }
  }
 }
 for(let i=0;i<s;i++)for(let h=1;h<5;h++)if(Z[i][h].length){
  const ls=Z[i][h],m=ls.reduce((s,j)=>s+w[j],0);
  let opposite=0;for(let u=0;u<ls.length;u++)for(let v=0;v<u;v++)if(negAt(U[i],U[ls[u]])===U[ls[v]])opposite+=w[ls[u]]*w[ls[v]];
  star[h]+=biclique(w[i],m,two(m)+opposite,(opposite?2:1)*two(w[i]));
 }
 // The maximum actual within-digit length is a rare local diameter in every contributing digit.
 const innerRare=Math.max(initialRare,Number(w.some(m=>m>1)));
 let rare=innerRare;
 for(let h=1;h<5;h++)if(W[h]){
  const M=Math.min(maxPair[h],Math.floor(star[h]/2));
  const k=Math.max(lo[h],Math.ceil(W[h]/M));
  rare+=M<=n?k:Math.max(0,k-Math.floor((W[h]-k)/n));
 }
 if(rare>=2)return true;
 const dir=V.slice(1).filter(v=>{const x=v%5,y=v/5|0;return x===1||(!x&&y===1);});
 for(const rareBank of (innerRare?[0]:[0,1,2,3,4])){
  if(rareBank&&!W[rareBank])continue;
  const Q=W.map((e,h)=>h===rareBank?1+Math.floor((e-1)/(n+1)):Math.floor(e/(n+1)));
  if(Q.some((q,h)=>q<lo[h]))continue;
  let twoPins=true;
  for(let j=0;j<s&&twoPins;j++)if(w[j]>1){
   for(let a=0;a<s&&twoPins;a++)if(a!==j)for(let b=0;b<a;b++)if(b!==j){
    const ax=U[a]%5-U[j]%5,ay=(U[a]/5|0)-(U[j]/5|0);
    const bx=U[b]%5-U[j]%5,by=(U[b]/5|0)-(U[j]/5|0);
    const collinear=mod(ax*by-ay*bx)===0;
    if(w[j]>(collinear?2:1)*Q[norm(U[a],U[j])]*Q[norm(U[b],U[j])]){twoPins=false;break;}
   }
  }
  if(!twoPins)continue;
  const choices=U.map((a,i)=>w[i]<2?dir:dir.filter(v=>U.every((b,j)=>{
   if(i===j)return true;
   const dx=a%5-b%5,dy=(a/5|0)-(b/5|0),x=v%5,y=v/5|0;
   const k=Q[norm(a,b)],parallel=mod(dx*y-dy*x)===0,perp=mod(dx*x+2*dy*y)===0;
   const max=perp?k*k:parallel?k*(k-1):k*(k-1)/2;
   return w[j]<=max;
  }) && [1,2,3,4].every(h=>{
   if(!Z[i][h].length)return true;const need=[0,0,0];
   for(const j of Z[i][h]){const dx=a%5-U[j]%5,dy=(a/5|0)-(U[j]/5|0),x=v%5,y=v/5|0;
    const p=mod(dx*x+2*dy*y),ix=Math.min(p,5-p),twice=mod(dx*y-dy*x)===0;
    need[ix]=Math.max(need[ix],Math.ceil(w[j]/(twice?2:1)));
   }
   return tagVectors(Q[h]).some(a=>a.every((z,i)=>z>=need[i]));
  })));
  if(choices.some(x=>!x.length))continue;
  let possible=true;
  for(let i=0;i<s;i++)for(let j=0;j<s;j++)if(i!==j&&w[i]>=2){
   const dx=U[i]%5-U[j]%5,dy=(U[i]/5|0)-(U[j]/5|0);
   const alwaysNonparallel=choices[i].every(v=>mod(dx*(v/5|0)-dy*(v%5))!==0);
   const noPerpendicular=choices[i].every(v=>mod(dx*(v%5)+2*dy*(v/5|0))!==0);
   if(noPerpendicular && w[i]>Q[norm(U[i],U[j])])possible=false;
   if(alwaysNonparallel&&w[i]*forks(Q[norm(U[i],U[j])],w[j])>two(w[j]))possible=false;
  }
  // A repeated-distance pair at digit j has an actual bisector through its midpoint.
  // Its outside anchors therefore all lie on one residue line through j.
  for(let j=0;j<s&&possible;j++)if(w[j]>=2){
   const byLine=new Map();
   for(let i=0;i<s;i++)if(i!==j){
    const dx=mod(U[i]%5-U[j]%5),dy=mod((U[i]/5|0)-(U[j]/5|0));
    const representative=dx?mod(dy*[0,1,3,2,4][dx]):5;
    const atMostOne=choices[i].every(v=>mod(dx*(v/5|0)-dy*(v%5))!==0);
    const demand=(atMostOne?w[i]:1)*forks(Q[norm(U[i],U[j])],w[j]);
    byLine.set(representative,Math.max(byLine.get(representative)||0,demand));
   }
   if([...byLine.values()].reduce((a,b)=>a+b,0)>two(w[j]))possible=false;
  }
  if(possible){
   const innerE=w.reduce((z,m)=>z+two(m),0),innerMax=1+Math.floor((innerE-1)/(n+1));
   if(innerMax===2 && w.some(m=>m>=4)){
    if(!rareBank && w.includes(5)&&w.filter(m=>m>=4).length>=2)continue;
    const yes=[1,2].some(f=>w.reduce((tot,m,i)=>{
     const actual=m===5?5:unit(m);
     const triple=m>=3&&m!==5&&dir.filter(v=>{const h=mod((v%5)**2+2*(v/5|0)**2);return (h===1||h===4?1:2)===f;}).every(v=>choices[i].includes(v));
     return tot+(triple?actual:Math.min(actual,Math.floor(m*m/4)));
    },0)>=n+1);
    if(!yes)continue;
   }
   return false;
  }
 }
 return true;
}
const sharpUnit=[0,0,1,3,5,7,9,12,14,18,20,23,27,30,33,37,41,43,46,50,54,57];
// Every two distinct centers have at most two common neighbors at a fixed distance.
function unit(m){
 if(m<sharpUnit.length)return sharpUnit[m];let best=0;
 for(let e=0;e<=m*(m-1)/2;e++){
  const d=Math.floor(2*e/m),b=2*e-d*m;
  if((m-b)*d*(d-1)+b*d*(d+1)<=2*m*(m-1))best=e;
 }
 return best;
}
const small=m=>m<4?1:m<6?2:m<8?3:m<10?4:m<13?5:m<14?6:7;
const out=[];
for(const r of input)for(const [s,shapes] of r.modes[0].raw){
 let checked=0,unresolved=0,samples=[];
 for(const shape of shapes){
  const t=r.t,n=t+s,p=shape.length,d=small(shape.at(-1)),E=shape.reduce((z,m)=>z+two(m),0),U=shape.reduce((z,m)=>z+unit(m),0);
  const initial=Math.max(0,d-Math.floor((E-d)/n),shape.some(m=>m+U-unit(m)<=n)?1:0);
  const weights=[...shape,...Array(s-p).fill(1)].sort((a,b)=>a-b),used=Array(s).fill(false),order=[];
  function go(){
   if(order.length===s){for(const V of all[s]){
    checked++;if(!classify(V,order,t,initial)){unresolved++;if(samples.length<Number(process.argv[3]||2))samples.push({digits:V,weights:[...order]});}
   }return;}
   for(let i=0;i<s;i++)if(!used[i]&&!(i&&weights[i]===weights[i-1]&&!used[i-1])){
    used[i]=true;order.push(weights[i]);go();order.pop();used[i]=false;
   }
  }go();
 }
 out.push({s,t:r.t,profiles:shapes.length,checked,unresolved,samples});
}
console.log(JSON.stringify(out,null,2));
