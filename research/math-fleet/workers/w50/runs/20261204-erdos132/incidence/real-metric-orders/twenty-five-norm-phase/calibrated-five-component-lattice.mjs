// Physical short triangles and rhombi in a connected calibrated-five norm component.
const Q=(x,y)=>x*x+x*y+y*y,mod=x=>(x%5+5)%5,pack=(x,y)=>mod(x)+5*mod(y);
const anchor=[[0,0],[0,5],[5,0],[5,5]];
function compatible(a,b){return a.every(([x,y])=>b.every(([u,v])=>{const D=Q(x-u,y-v);return D<=75&&D!==64;}));}
function physicalMasks(){
 const groups=Array.from({length:25},()=>[]);for(let x=-15;x<=19;x++)for(let y=-15;y<=19;y++)if(compatible([[x,y]],anchor))groups[pack(x,y)].push([x,y]);
 const poses=[];for(let i=0;i<25;i++){const g=groups[i];for(let mask=1;mask<1<<g.length;mask++){
  const p=g.filter((_,j)=>mask>>j&1),d=p.flatMap(([x,y],j)=>p.slice(0,j).map(([u,v])=>Q(x-u,y-v)));
  const T=p.length===3&&d.every(z=>z===25),R=p.length===4&&d.filter(z=>z===25).length===5&&d.includes(75);if(T||R)poses.push({i,p,R});
 }}
 const bit=poses.map((_,i)=>1n<<BigInt(i)),index=new Map(bit.map((x,i)=>[x,i])),near=poses.map((a,i)=>poses.reduce((m,b,j)=>i!==j&&compatible(a.p,b.p)?m|bit[j]:m,0n));
 const distinct=new Map();let cliques=0;
 function visit(mask,P,X){
  if(!P&&!X){cliques++;let T=0,R=0;for(let b=mask;b;b&=b-1n){const p=poses[index.get(b&-b)];T|=1<<p.i;if(p.R)R|=1<<p.i;}distinct.set([T,R].join(),[T,R]);return;}
  let pivot=-1,score=-1;for(let b=P|X;b;b&=b-1n){const i=index.get(b&-b),v=(P&near[i]).toString(2).replaceAll("0","").length;if(v>score){pivot=i;score=v;}}
  for(let b=P&~near[pivot];b;b&=b-1n){const v=b&-b,i=index.get(v);visit(mask|v,P&near[i],X&near[i]);P^=v;X|=v;}
 }
 visit(0n,(1n<<BigInt(poses.length))-1n,0n);
 const rows=[...distinct.values()],maximal=rows.filter(([t,r],j)=>!rows.some(([u,s],i)=>i!==j&&!(t&~u)&&!(r&~s)));
 if(poses.length!==71||cliques!==353||rows.length!==347||maximal.length!==311)throw Error("changed calibrated lattice census");
 return maximal;
}
let physical;const cache=new Map();
function originalMasks(root,h){const key=5*root+h;if(cache.has(key))return cache.get(key);physical??=physicalMasks();const seen=new Map();
 for(let a=0;a<5;a++)for(let b=0;b<5;b++)if(mod((a*a+2*b*b)*h)===4)for(const sign of [1,-1]){
  const inverse=[];for(let raw=0;raw<25;raw++){const x=mod(raw%5-root%5),y=mod(sign*((raw/5|0)-(root/5|0))),u=mod(a*x-2*b*y),v=mod(a*y+b*x);inverse[pack(u-3*v,v)]=1<<raw;}
  function move(mask){let res=0;for(let b=mask;b;b&=b-1)res|=inverse[31-Math.clz32(b&-b)];return res;}
  for(const [t,r] of physical){const T=move(t),R=move(r);seen.set([T,R].join(),[T,R]);}
 }
 const rows=[...seen.values()];cache.set(key,rows);return rows;
}
export function compatibleCalibratedComponents(U,h,R,marked,near){
 const active=R|marked;let left=active;
 while(left){let component=left&-left,previous=0;while(component!==previous){previous=component;for(let b=component;b;b&=b-1)component|=near[31-Math.clz32(b&-b)][h]&active;}
  left&=~component;const rs=component&R;if(!rs)continue;let T=0,P=0;
  for(let b=component;b;b&=b-1){const i=31-Math.clz32(b&-b);T|=1<<U[i];if(rs&1<<i)P|=1<<U[i];}
  const root=U[31-Math.clz32(rs&-rs)];if(!originalMasks(root,h).some(([t,r])=>!(T&~t)&&!(P&~r)))return false;
 }return true;
}
if(process.argv[1]&&import.meta.url===(await import("node:url")).pathToFileURL(process.argv[1]).href){const dist={};for(const [t,r]of physicalMasks()){const count=x=>x.toString(2).replaceAll("0","").length,k=[count(t),count(r)];dist[k]=(dist[k]||0)+1;}console.log(JSON.stringify(dist,null,2));}
