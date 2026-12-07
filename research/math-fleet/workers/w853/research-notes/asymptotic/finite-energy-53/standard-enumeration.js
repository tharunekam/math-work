"use strict";
const assert=require('node:assert/strict');
function enumerate(n,L,features,tests,directions,gram,visit,context,onLeaf){
 const lower=tests.length,k=tests[0].length,D=directions.length,r=features.length,N=n-1;
 assert(n===r&&tests.length>0&&tests.length<31&&directions.every(a=>a.length===k&&a.every(x=>Number.isSafeInteger(x)&&x>=0)));
 const cutoff=directions.map(a=>tests.map(t=>safe(a.reduce((v,x,i)=>v+BigInt(x)*BigInt(t[i]),0n))));
 function safe(x){const u=Number(x);assert(Number.isSafeInteger(u)&&BigInt(u)===x);return u;}
 const pg=context(n,L,gram),layers=[];
 visit(n,L,(i,cur,next,edges)=>{const B=new Int32Array(next.length);for(let v=0;v<next.length;v++){const key=next[v],e=key%(L+1),mask=(key-e)/(L+1),p=pg.primitive(i,mask),S=i===N?0:gram.diagTwice[i]*p*p+L*gram.off[i]*p-pg.correct(i,key,p),x=Math.ceil(5*S/(6*n*n));assert(Number.isSafeInteger(5*S)&&Number.isSafeInteger(x)&&BigInt(x)*BigInt(6*n*n)>=BigInt(5*S)&&Math.abs(x)<2**31);B[v]=x;}const off=new Int32Array(cur.length+1);for(let j=0;j<edges.length;j+=3)off[edges[j]+1]++;for(let j=1;j<off.length;j++)off[j]+=off[j-1];layers.push({i,cur:cur.length,edges:Int32Array.from(edges),off,B,table:Array.from({length:n},()=>new Float64Array(D))});});
 const suf=layers.map(x=>{let a=new Float64Array(x.cur*D);a.fill(-Infinity);return a;});suf.push(new Float64Array(D));const nc=directions.map(a=>a[2]+a[3]+a[4]);
 for(let h=0;h<D;h++){let bound=0n;for(let z=layers.length-1;z>=0;z--){const y=layers[z],i=y.i;let max=0n;for(let j=1;j<n;j++)if(features[i][j]){let v=directions[h].reduce((s,x,k)=>s+BigInt(x)*BigInt(features[i][j][k]),0n);y.table[j][h]=safe(v);max=max<(v<0n?-v:v)?(v<0n?-v:v):max;}let top=0;for(const v of y.B)top=Math.max(top,Math.abs(v));bound+=max+BigInt(top)*BigInt(nc[h]);assert(bound<=BigInt(Number.MAX_SAFE_INTEGER));
 for(let e=0;e<y.edges.length;e+=3){const from=y.edges[e],to=y.edges[e+1],j=y.edges[e+2],tail=suf[z+1][to*D+h];if(tail===-Infinity)continue;const v=tail+y.table[j][h]+nc[h]*y.B[to];if(v>suf[z][from*D+h])suf[z][from*D+h]=v;}}}
 let visits=0,leaves=0;const f=Array(n).fill(0),sum=new Float64Array(D);
 function dfs(i,id,set){visits++;if(suf[i][id*D]===-Infinity)return;for(let a=0;a<D&&set;a++){let x=set,high=sum[a]+suf[i][id*D+a];while(x){let j=31-Math.clz32(x&-x);x&=x-1;if(high<cutoff[a][j])set&=~(1<<j);}}if(!set)return;if(i===layers.length){leaves++;onLeaf(f,set);return;}const y=layers[i];for(let e=3*y.off[id];e<3*y.off[id+1];e+=3){const to=y.edges[e+1],j=y.edges[e+2],cost=y.table[j],q=y.B[to];f[y.i]=j;for(let a=0;a<D;a++)sum[a]+=cost[a]+nc[a]*q;dfs(i+1,to,set);for(let a=0;a<D;a++)sum[a]-=cost[a]+nc[a]*q;}}
 dfs(0,0,(1<<lower)-1);return {n,L,cells:lower,directions:D,visits,leaves};
}
module.exports={enumerate};
