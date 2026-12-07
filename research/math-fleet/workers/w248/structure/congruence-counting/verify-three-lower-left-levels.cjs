'use strict';
function assign(edges){
 const mate=new Map();let assigned=0;
 function extend(i,seen){for(const x of edges[i])if(!seen.has(x)){seen.add(x);if(!mate.has(x)||extend(mate.get(x),seen)){mate.set(x,i);return true;}}return false;}
 for(let i=0;i<edges.length;i++)if(extend(i,new Set()))assigned++;
 return assigned;
}

function ordinaryColumn(){
 let patterns=0,assigned=0;
 for(let mask=0;mask<512;mask++){
   const bad=Array.from({length:9},(_,i)=>i-4).filter((_,i)=>mask>>i&1);
   if(bad.includes(0)||bad.length>3)continue;
   const edges=[];
   for(let b=-4;b<=4;b++){
     const requests=Number(Math.abs(b)<=1)+Number(bad.includes(b));
     for(let i=0;i<requests;i++)edges.push([b,b-1,b+1].filter(x=>Math.abs(x)<=4));
   }
   if(assign(edges)!==edges.length)throw Error('deficient ordinary strip');patterns++;assigned+=edges.length;
 }
 return {patterns,assigned};
}

function centralBoard(t,p){
 const small=x=>p===0?Math.abs(x)<=1:[0,1,p-1].includes((x%p+p)%p);
 const edges=[];
 for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++){
   const right=Math.abs(b)>1,left=Math.abs(a)>1&&(t===null||!small(a*b-t));
   const targets=[[a,b],[a-1,b],[a+1,b],[a,b-1],[a,b+1]]
     .filter(([x,y])=>Math.abs(x)<=4&&Math.abs(y)<=4&&!(y===0&&Math.abs(x)<=1))
     .map(([x,y])=>(x+4)*9+y+4);
   for(let k=0;k<2-Number(right)-Number(left);k++)edges.push(targets);
 }
 if(assign(edges)!==edges.length)throw Error('deficient central board '+[t,p]);
 return edges.length;
}
function bareUnion(p,l,explain=false){
 const mod=x=>(x%p+p)%p,proj=v=>{const a=v.map(mod);return (a.find(x=>x)>p/2?a.map(x=>mod(-x)):a).join(',');};
 let E=new Map;
 for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c of [0,l,p-l])for(let d=0;d<p;d++)if(mod(a*d-b*c)===1){
 let x=[a,b,c,d],k=proj(x),v=[x,[a,b+a,c,d+c],[a,b-a,c,d-c],[a+c,b+d,c,d],[a-c,b-d,c,d],[b,-a,d,-c],[-c,-d,a,b]].map(proj);E.set(k,v);}
 let arr=[...E.values()],M=new Map;function path(i,s){for(let v of arr[i>>1])if(!s.has(v)){s.add(v);if(!M.has(v)||path(M.get(v),s)){M.set(v,i);return true;}}return false;}let k=0;for(let i=0;i<2*arr.length;i++)if(path(i,new Set))k++;const result={p,l,sources:arr.length,closed:new Set(arr.flat()).size,targets:k};
 if(explain&&k<2*arr.length){
   const matched=new Set(M.values()),queue=[],seen=new Set();
   for(let i=0;i<2*arr.length;i++)if(!matched.has(i)){seen.add(i);queue.push(i);}
   for(let i=0;i<queue.length;i++)for(const target of arr[queue[i]>>1]){
     if(!M.has(target))throw Error('augmenting path remains');
     const j=M.get(target);if(!seen.has(j)){seen.add(j);queue.push(j);}
   }
   const indices=[...new Set(queue.map(i=>i>>1))].sort((a,b)=>a-b),keys=[...E.keys()];
   const neighbors=new Set(indices.flatMap(i=>arr[i]));
   if(neighbors.size>=2*indices.length)throw Error('nondeficient obstruction');
   result.hall={sources:indices.map(i=>keys[i].split(',').map(Number)),neighbors:neighbors.size};
 }
 return result;
}
function ballObstruction(){
 const I=[1,0,0,1],marks=[[0,-1,1,0],[1,1,0,1],[1,-1,0,1]];
 function mul([a,b,c,d],[e,f,g,h]){
   const v=[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];return v.find(x=>x!==0)<0?v.map(t=>-t):v;
 }
 let ball=new Map([[I.join(),I]]),summary=[];
 for(let r=1;r<=4;r++){
   const next=new Map(ball);
   for(const x of ball.values())for(const y of marks){const v=mul(x,y);next.set(v.join(),v);}
   ball=next;
   if(r===3){if([...ball.values()].some(v=>Math.abs(v[2])>1||v.some(x=>Math.abs(x)>3)))throw Error('short ball');}
   summary.push(ball.size);
 }
 if(summary.join()!=='4,10,20,36')throw Error('marked integral balls');
 return summary;
}
function physical(p,l){
 const mod=x=>(x%p+p)%p;
 const inverse=Array(p).fill(0);
 for(let x=1;x<p;x++)for(let y=1;y<p;y++)if(mod(x*y)===1){inverse[x]=y;break;}
 const inv=x=>inverse[mod(x)];if(!inv(l))throw Error('unit required');
 const small=x=>[0,1,p-1].includes(mod(x)),range=x=>Math.min(mod(x),p-mod(x))<=4;
 const key=v=>{v=v.map(mod);return (v.find(x=>x)>p/2?v.map(x=>mod(-x)):v).join(',');};
 const rs=([a,b,c,d])=>[b,-a,d,-c],ls=([a,b,c,d])=>[-c,-d,a,b];
 const near=([a,b,c,d])=>[[a,b,c,d],[a+c,b+d,c,d],[a-c,b-d,c,d],[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-c,-d,a,b]].map(key);
 const t=inv(l*l),grid=(x,y)=>[mod(l*x),mod(l*(x*y-t)),l,mod(l*y)];
 const targets=new Set(),sources=new Map();
 function take(v,w){const u=key(v),z=key(w);if(targets.has(z)||!near(v).includes(z))throw Error('physical collision '+[p,l,u,z]);targets.add(z);sources.set(u,(sources.get(u)||0)+1);}
 for(let d=1;d<=(p-1)/2;d++)if(inv(d))for(let b=0;b<p;b++){
   const x=[inv(d),b,0,d];take(x,x);
   take(x,small(d*inv(l))&&!small(b*inv(l))?ls(x):rs(x));
 }
 const jobs=new Map();
 for(let a=0;a<p;a++)for(let b=0;b<p;b++){
   const v=grid(a,b);
   if(!range(b)){take(v,v);take(v,rs(v));continue;}
   const right=!small(b),left=!small(a)&&!small(a*b-t);
   if(right)take(v,rs(v));if(left)take(v,ls(v));
   for(let i=0;i<2-Number(right)-Number(left);i++){
     const central=range(a),group=central?-1:a,choices=[[a,b],[a,b-1],[a,b+1]];
     if(central)choices.push([a-1,b],[a+1,b]);
     const edges=choices.filter(([x,y])=>range(y)&&(!central||range(x))&&!(mod(y)===0&&small(x))).map(([x,y])=>[mod(x),mod(y)]);
     if(!jobs.has(group))jobs.set(group,[]);jobs.get(group).push({v,edges});
   }
 }
 for(const group of jobs.values()){
   const mate=new Map();
   function add(i,seen){for(const xy of group[i].edges){const j=xy[0]*p+xy[1];if(seen.has(j))continue;seen.add(j);if(!mate.has(j)||add(mate.get(j),seen)){mate.set(j,i);return true;}}return false;}
   for(let i=0;i<group.length;i++)if(!add(i,new Set()))throw Error('unmatched physical demand');
   for(const [j,i] of mate)take(group[i].v,grid(Math.floor(j/p),j%p));
 }
 if(sources.size!==p*p+p*inverse.filter(Boolean).length/2||[...sources.values()].some(x=>x!==2)||targets.size!==2*sources.size)throw Error('wrong physical totals');
 return targets.size;
}
function physicalCensus(){
 const rows=[];
 for(const p of [11,13,17,19,23,29,31,37,41,43,47,53,59,61]){
   let cases=0,targets=0;
   for(let l=1;l<=p/2;l++)if(l**4%p!==1){targets+=physical(p,l);cases++;}
   rows.push([p,cases,targets]);
 }
 return rows;
}

function check(){
 const integer=[];
 for(let h=-17;h<=17;h++)if(Math.abs(h)>1)integer.push([h,centralBoard(h,0)]);
 integer.push([null,centralBoard(null,0)]);
 const finite=[];
 for(const p of [11,13,17,19,23,29,31])for(let t=2;t<p-1;t++)finite.push([p,t,centralBoard(t,p)]);
 const small=[3,5,7].flatMap(p=>Array.from({length:(p-1)/2},(_,i)=>bareUnion(p,i+1)));
 if(small.some(a=>a.targets>=2*a.sources))throw Error('small obstruction');
 return {ordinary:ordinaryColumn(),integer,finite,small,ball:ballObstruction(),physical:physicalCensus()};
}
if(require.main===module)console.log(JSON.stringify(check()));
module.exports={check,centralBoard,ordinaryColumn,assign,bareUnion,physical};

