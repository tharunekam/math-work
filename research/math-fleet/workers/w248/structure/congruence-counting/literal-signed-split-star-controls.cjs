'use strict';
function direct(n){
 const mod=t=>(t%n+n)%n,rank=new Int32Array(n*n);rank.fill(-1);
 function bez(a,b){if(!b)return [a,1,0];const [g,x,y]=bez(b,a%b);return [g,y,x-Math.floor(a/b)*y];}
 const rows=[];
 for(let a=0;a<n;a++)for(let b=0;b<n;b++){const [g,x,y]=bez(a,b),[h,u]=bez(g,n);if(h!==1)continue;rank[a*n+b]=rows.length;rows.push([a,b,mod(-y*u),mod(x*u)]);}
 const key=(aa,bb,cc,dd)=>{const a=mod(aa),b=mod(bb),i=rank[a*n+b];if(i<0)throw Error('row');const r=rows[i];return i*n+mod(r[3]*cc-r[2]*dd);};
 const dist=new Uint8Array(rows.length*n);dist.fill(255);const id=key(1,0,0,1),q=new Uint32Array(dist.length);let count=1,read=0,D=0;q[0]=id;dist[id]=0;
 while(read<count){const z=q[read++],t=z%n,[a,b,c0,d0]=rows[Math.floor(z/n)],c=mod(c0+a*t),d=mod(d0+b*t),h=dist[z];
  for(const y of [key(b,-a,d,-c),key(-b,a,-d,c),key(a,b+a,c,d+c),key(a,b-a,c,d-c)])if(dist[y]===255){q[count++]=y;dist[y]=h+1;D=Math.max(D,h+1);}
 }if(count!==dist.length)throw Error('signed coverage');
 const both=(a,b,c,d)=>[dist[key(a,b,c,d)],dist[key(-a,-b,-c,-d)]],cases=[];
 for(let k=1;2*(k+1)<n;k++){const center=both(1,k,0,1);
  if(center[1]!==D||center[0]===D)continue;
  const delta=D-k,inside=both(1,k-1,0,1),out=both(1,k+1,0,1),turn=both(k,-1,1,0);
  if(center[0]!==k||![1,2].includes(delta)||Math.min(...inside)!==k-1||turn.some(h=>h!==D-1)||out.some(h=>h<D-1)||delta===2&&Math.min(...out)!==D-1)throw Error('signed star '+n+','+k);
  const signedPositions=[...center,...inside,...out,...turn].filter(h=>h>=D-1).length;
  if(signedPositions<(delta===1?7:6))throw Error('incorrect sign budget');
  cases.push({k,delta,center,inside,out,turn,signedPositions});
 }return {n,order:count,D,cases};
}
function verify(levels){return levels.map(direct);}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.slice(2).map(Number))));module.exports={direct,verify};
