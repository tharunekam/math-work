export const pack = (S,ks,rng,settings,fixed=[])=>{
 let free=[[0,0,S,S]],pos=[],placed=new Set();
 function occupy(t){const[k,x,y,w,h]=t,X=x+w,Y=y+h,next=[];for(const [u,v,a,b]of free){const U=u+a,V=v+b;if(u>=X||v>=Y||U<=x||V<=y){next.push([u,v,a,b]);continue;}if(u<x)next.push([u,v,x-u,b]);if(v<y)next.push([u,v,a,y-v]);if(U>X)next.push([X,v,U-X,b]);if(V>Y)next.push([u,Y,a,V-Y]);}
 free=next.filter(([u,v,a,b],i)=>!next.some(([U,V,A,B],j)=>i!==j&&U<=u&&V<=v&&U+A>=u+a&&V+B>=v+b&&(U!==u||V!==v||A!==a||B!==b||j<i)));pos.push(t);placed.add(k);}
 for(const t of fixed)occupy(t);
 const rows=ks.filter(k=>!placed.has(k)).map(k=>[k,k+settings.noise*rng()]).sort((a,b)=>b[1]-a[1]);let leftover=[];
 for(const [k]of rows){let opt=null,best=Infinity;for(const [u,v,a,b]of free)for(let rot=0;rot<2;rot++){const w=k+rot,h=k+1-rot;if(w>a||h>b)continue;
 for(let j=0;j<4;j++){const x=j&1?u+a-w:u,y=j&2?v+b-h:v,dx=a-w,dy=b-h,edges=(x===0||x+w===S?1:0)+(y===0||y+h===S?1:0);let c=[Math.min(dx,dy)+Math.max(dx,dy)/S,Math.max(dx,dy)+.05*Math.min(dx,dy),a*b-w*h,Math.min(x,S-x-w)+Math.min(y,S-y-h),Math.max(x+w,y+h)][settings.metric];
  c-=settings.edge*edges;c+=settings.jitter*rng();if(c<best){best=c;opt=[k,x,y,w,h];}}}
 if(opt)occupy(opt);else leftover.push(k);}
 const area=pos.reduce((a,t)=>a+t[3]*t[4],0);return {side:S,placed:pos,missing:leftover,area};
};
export const search = (S,ks,run,iterations,seed=495,bases=[])=>{
 if(ks.reduce((a,k)=>a+k*(k+1),0)!==S*S)throw Error('square area mismatch'); let v=seed>>>0;const rand=()=>{v=(Math.imul(v,1664525)+1013904223)>>>0;return v/4294967296;};const bag=bases.slice(),found=[],records=[];let best=bag.length?Math.max(...bag.map(x=>x.area)):0,done=0;
 for(let it=0;it<iterations;it++){let fixed=[];if(bag.length&&rand()<.75){const old=bag[Math.floor(rand()*bag.length)],p=.2+.68*rand();if(rand()<.65){const x=S*rand(),y=S*rand(),rad=S*(.18+rand()*.55);fixed=old.placed.filter(t=>Math.max(Math.abs(t[1]+t[3]/2-x),Math.abs(t[2]+t[4]/2-y))>rad&&rand()<.97);}else fixed=old.placed.filter(()=>rand()<p);}
 const metric=Math.floor(rand()*5),settings={metric,noise:rand()*ks.length*.8,jitter:metric===2?rand()*S*1.4:rand()*S/9,edge:rand()*(metric===2?S:3)};
 const z=run(S,ks,rand,settings,fixed);done++;if(!z.missing.length){if(z.area!==S*S)throw Error("missing area");best=z.area;found.push(z);break;}
 if(z.area>best){best=z.area;records.push({it,area:z.area,missing:z.missing});}if(bag.length<28||z.area>=Math.min(...bag.map(b=>b.area))){if(!bag.some(q=>q.missing.join(',')===z.missing.join(',')&&q.placed.slice(-4).join('|')===z.placed.slice(-4).join('|'))){bag.push(z);bag.sort((x,y)=>y.area-x.area);if(bag.length>28)bag.pop();}}}return {done,best,records,found,bag};
};
export const diverseSearch = (side, labels, pack, iterations, seed, bases=[]) => {
 let state=seed>>>0;const random=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296};
 let pool=bases.slice(),bestArea=Math.max(0,...pool.map(p=>p.area)),bestCount=Math.max(0,...pool.map(p=>p.placed.length)),answer=null;
 const records=[];let done=0;
 const rank=(p,w)=>p.area+w*p.placed.length;
 function retain(p){
  if(pool.some(q=>q.area===p.area&&q.placed.length===p.placed.length&&q.placed.slice(-3).join('|')===p.placed.slice(-3).join('|')))return;
  pool.push(p);if(pool.length<=48)return;
  const chosen=new Set();
  for(const weight of [0,300,1500,8000])for(const p of [...pool].sort((a,b)=>rank(b,weight)-rank(a,weight)).slice(0,10))chosen.add(p);
  while(chosen.size<48)chosen.add(pool[Math.floor(random()*pool.length)]);
  pool=[...chosen];
 }
 for(let it=0;it<iterations;it++){
  let fixed=[];
  if(pool.length&&random()<.93){
   const parent=pool[Math.floor(random()*pool.length)],chance=random();
   if(chance<.55){const x=side*random(),y=side*random(),radius=side*(.08+.42*random());fixed=parent.placed.filter(t=>Math.max(Math.abs(t[1]+t[3]/2-x),Math.abs(t[2]+t[4]/2-y))>radius&&random()<.99);}
   else if(chance<.80){const count=3+Math.floor(random()*20),order=parent.placed.map((t,i)=>[i,random()]).sort((a,b)=>a[1]-b[1]);const removed=new Set(order.slice(0,count).map(x=>x[0]));fixed=parent.placed.filter((_,i)=>!removed.has(i));}
   else fixed=parent.placed.filter(()=>random()<.2+.65*random());
  }
  const metric=Math.floor(random()*5),settings={metric,noise:random()*55,jitter:metric===2?random()*side:random()*20,edge:random()*(metric===2?side:5)};
  const p=pack(side,labels,random,settings,fixed);done++;
  if(p.area>bestArea||p.placed.length>bestCount){bestArea=Math.max(bestArea,p.area);bestCount=Math.max(bestCount,p.placed.length);records.push({iteration:it,area:p.area,count:p.placed.length,missing:p.missing});}
  retain(p);if(p.missing.length===0){answer=p;break;}
 }
 return {done,bestArea,bestCount,answer,records,pool};
};
