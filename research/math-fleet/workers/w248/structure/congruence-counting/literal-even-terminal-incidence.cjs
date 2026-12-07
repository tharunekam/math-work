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
 let tSigned=0,s=0,T=0,P=0;for(const id of q){
  if(dist[id]===D-1){P++;continue;}if(dist[id]!==D)continue;T++;
  const phase=id%n,[a,b,c0,d0]=rows[Math.floor(id/n)],c=mod(c0+a*phase),d=mod(d0+b*phase);
  if(dist[key(-a,-b,-c,-d)]===D)tSigned++;else s++;
 }
 if(tSigned%2||tSigned+s!==T)throw Error('terminal signs');
 const t=tSigned/2,lower=2*Math.ceil((3*t+s)/2)+s;
 return {n,order:count,D,t,s,T,P,lower,excess:P-lower};
}
function verify(levels){return levels.map(direct);}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.slice(2).map(Number))));module.exports={direct,verify};
