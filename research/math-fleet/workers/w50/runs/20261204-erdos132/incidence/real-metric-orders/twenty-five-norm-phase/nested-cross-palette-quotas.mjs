import {readFileSync} from "node:fs";
const data=JSON.parse(readFileSync(process.argv[2],"utf8")),maxSupport=Number(process.argv[3]||5);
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

function richMarked(U){
 const s=U.length,normMask=U.reduce((mask,u,i)=>{for(let j=0;j<i;j++)mask|=1<<(norm(u,U[j])-1);return mask;},0);
 let best=0;const ok=[];
 for(let low=0;low<16;low++)if(!(low&~normMask)){
  let yes=true;
  for(let i=0;i<s&&yes;i++){
   let vx=0,vy=0;
   for(let j=0;j<s;j++)if(j!==i&&(low&1<<(norm(U[i],U[j])-1))){
    const dx=U[j]%5-U[i]%5,dy=(U[j]/5|0)-(U[i]/5|0);
    if((vx||vy)&&mod(vx*dy-vy*dx)){yes=false;break;}vx=dx;vy=dy;
   }
  }
  if(yes){best=Math.max(best,bits(low));ok.push(low);}
 }
 return {h:bits(normMask),low:best,minimum:3*bits(normMask)-best,ok};
}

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

function possibleCross(U,w,c,min,max){
 const s=U.length,W=[0,0,0,0,0],lo=[0,0,0,0,0],maxPair=[0,0,0,0,0],star=[0,0,0,0,0],Z=Array.from({length:s},()=>Array.from({length:5},()=>[]));
 for(let i=0;i<s;i++)for(let j=0;j<i;j++){
  const h=norm(U[i],U[j]),a=w[i],b=w[j];W[h]+=a*b;
  const L=Math.min(a,b)>=2?Math.max(Math.ceil(Math.sqrt(Math.max(a,b))),a>=4&&b>=4?3:0):1;
  lo[h]=Math.max(lo[h],L);maxPair[h]+=biclique(a,b,two(b),two(a));Z[i][h].push(j);Z[j][h].push(i);
 }
 for(let i=0;i<s;i++)for(let h=1;h<5;h++)if(Z[i][h].length){
  const ls=Z[i][h],m=ls.reduce((s,j)=>s+w[j],0);
  let opposite=0;for(let u=0;u<ls.length;u++)for(let v=0;v<u;v++)if(negAt(U[i],U[ls[u]])===U[ls[v]])opposite+=w[ls[u]]*w[ls[v]];
  star[h]+=biclique(w[i],m,two(m)+opposite,(opposite?2:1)*two(w[i]));
 }
const qlo=[0,0,0,0,0],qhi=[0,0,0,0,0];let sumlo=0,sumhi=0;
 for(let h=1;h<=4;h++)if(W[h]){const M=Math.min(max,maxPair[h],Math.floor(star[h]/2));if(M<min)return false;qlo[h]=Math.max(lo[h],Math.ceil(W[h]/M));qhi[h]=Math.floor(W[h]/min);if(qlo[h]>qhi[h])return false;sumlo+=qlo[h];sumhi+=qhi[h];}
 if(sumlo>c||sumhi<c)return false;
 const dir=V.slice(1).filter(v=>{const x=v%5,y=v/5|0;return x===1||(!x&&y===1);});
 function test(Q){let twoPins=true;
  for(let j=0;j<s&&twoPins;j++)if(w[j]>1){
   for(let a=0;a<s&&twoPins;a++)if(a!==j)for(let b=0;b<a;b++)if(b!==j){
    const ax=U[a]%5-U[j]%5,ay=(U[a]/5|0)-(U[j]/5|0);
    const bx=U[b]%5-U[j]%5,by=(U[b]/5|0)-(U[j]/5|0);
    const collinear=mod(ax*by-ay*bx)===0;
    if(w[j]>(collinear?2:1)*Q[norm(U[a],U[j])]*Q[norm(U[b],U[j])]){twoPins=false;break;}
   }
  }
  if(!twoPins)return false;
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
  if(choices.some(x=>!x.length))return false;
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
return possible;}
 const Q=[0,0,0,0,0];function assign(h,left){if(h===5)return left===0&&test(Q);for(let j=qlo[h];j<=Math.min(left,qhi[h]);j++){Q[h]=j;if(assign(h+1,left-j))return true;}return false;}
 return assign(1,c);
}
function caseExist(row,quota,maximum){
 const s=row.w.length,w=row.w;
 if(row.k===1&&(w.some(x=>x>=3)&&w.filter(x=>x>=2).length>=2||w.filter(x=>x>=2).length>=8))return null;
 if(row.k===2&&w.at(-1)>=4&&w.filter(x=>x>=3).length>=6&&row.c<8)return null;
 let found=null;const order=[],used=Array(s).fill(false);
 function go(){
  if(order.length===s){
   for(const U of all[s]){
    if(row.k===2&&w.at(-1)>=4&&row.c<=7&&w.filter(m=>m>=3).length===5){
     const M=U.filter((_,i)=>order[i]>=3),ax=M[1]%5-M[0]%5,ay=(M[1]/5|0)-(M[0]/5|0);
     if(M.slice(2).some(v=>mod(ax*((v/5|0)-(M[0]/5|0))-ay*(v%5-M[0]%5))))continue;
    }
    if(!possibleCross(U,order,row.c,quota,maximum))continue;
    if(row.k===2&&w.at(-1)>=4&&richMarked(U.filter((z,i)=>order[i]>=3)).minimum>row.c)continue;
    found={U,order:[...order]};return true;
   }
   return false;
  }
  for(let i=0;i<w.length;i++)if(!used[i]&&(!i||w[i]!==w[i-1]||used[i-1])){used[i]=true;order.push(w[i]);if(go())return true;order.pop();used[i]=false;}
  return false;
 }go();return found;
}

for(const row of data.remaining.filter(r=>r.w.length<=maxSupport)){const witness=caseExist(row,data.quota,data.ordinaryCap);console.log(JSON.stringify({row,witness}));}
