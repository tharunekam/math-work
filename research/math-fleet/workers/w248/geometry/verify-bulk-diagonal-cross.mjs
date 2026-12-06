function checkGrid(m,originS=0,originT=0){
 if(m<3||m%2!==1)throw Error('odd modulus >=3 required');const md=x=>(x%m+m)%m,k=(m-1)/2,src=new Map(),dst=new Map(),points=new Set(),targets=new Set();
 const key=(s,t)=>md(s+originS)*m+md(t+originT);
 function add(s,t,a,b,v){if(v===0)return;const ds=md(a-s),dt=md(b-t);if(!(ds===0&&dt===0)&&!((ds===1||ds===m-1)&&(dt===1||dt===m-1)))throw Error('not a marked move');
  const x=key(s,t),y=key(a,b);src.set(x,(src.get(x)??0)+v);dst.set(y,(dst.get(y)??0)+v);}
 for(let i=1;i<m;i++){add(0,i,0,i,2*k);add(i,0,i,0,2*k);points.add(key(0,i));points.add(key(i,0));}
 for(const side of [-1,1])for(const sign of [-1,1])for(let i=0;i<k;i++){const a=sign*(2*i+2),b=sign*(2*i+1),c=sign*(2*i+3);add(0,a,side,b,k+i);add(0,a,side,c,k-1-i);add(a,0,b,side,k+i);add(a,0,c,side,k-1-i);}
 for(const p of points){targets.add(p);const s=Math.floor(p/m)-originS,t=p%m-originT;for(const a of [-1,1])for(const b of [-1,1])targets.add(key(s+a,t+b));}
 if(src.size!==2*m-2||dst.size!==6*m-10||targets.size!==dst.size)throw Error('size');for(const p of points)if(src.get(p)!==6*k-2)throw Error('supply');for(const p of targets)if(dst.get(p)!==2*k)throw Error('target');
 return {m,sources:src.size,closedTargets:dst.size,supply:6*k-2,capacity:2*k};
}
function checkMatrix(n){const md=x=>(x%n+n)%n,set=new Map(),gcd=(x,y)=>y?gcd(y,x%y):x;let nonunit=0;
 for(let a=1;a<n;a++)for(let c=1;c<n;c++)for(const d of new Set([a,md(-a)]))for(let b=0;b<n;b++)if(md(a*d-b*c)===1){
 const M=[a,b,c,d],y=[M,[a,a+b,c,c+d],[a,b-a,c,d-c],[a+c,b+d,c,d],[a-c,b-d,c,d]];if(gcd(c,n)>1){nonunit++;let z=a*n+c;if(!set.has(z))set.set(z,new Set());set.get(z).add(d);continue;}
 const inv=Array.from({length:n},(_,i)=>i).find(i=>i*c%n===1),q=y.map(([A,b,C,D])=>[md((A+D)*inv),md((A-D)*inv)]);for(const[s,t]of q.slice(1)){let ds=md(s-q[0][0]),dt=md(t-q[0][1]);if(![1,n-1].includes(ds)||![1,n-1].includes(dt))throw Error('incorrect matrix move');}}
 for(const ds of set.values())if(ds.size!==1)throw Error('two signs on nonunit column');return {n,nonunitMatrices:nonunit,nonunitColumns:set.size};
}
const result={grids:Array.from({length:99},(_,i)=>checkGrid(2*i+3)),translated:checkGrid(101,27,43),matrix:[3,5,7,9,15,21,27,33,45,51,55].map(checkMatrix)};
console.log(JSON.stringify(result,null,2));
