'use strict';
// Orientation classes 0,1,2,3 represent (4,0),(5,0),(6,0),(6,1), with (size, old fork cost).
function markedDomains(word){
 const n=15,all=32767,pc=new Uint8Array(32768);for(let x=1;x<=all;x++)pc[x]=1+pc[x&(x-1)];
 const V=Array.from({length:n},(_,i)=>i),link=V.map(()=>new Uint16Array(n)),D=V.map(()=>[[],[],[],[]]);let p=0;
 for(let i of V)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(word[p++]==='1'){
   link[i][j]|=1<<k;link[i][k]|=1<<j;link[j][i]|=1<<k;link[j][k]|=1<<i;link[k][i]|=1<<j;link[k][j]|=1<<i;
 }
 for(let x of V){
   const adj=link[x],dom=D[x];
   function rec(m,c,t,cand){
     if(t>=4){if(!c)dom[t-4].push(m);else if(t===6)dom[3].push(m);if(t===6)return;}
     const need=(c?6:4)-t;
     while(cand&&(need<=0||pc[cand]>=need)){const b=cand&-cand;cand-=b;const d=c+pc[m&adj[31-Math.clz32(b)]];if(d<=1)rec(m|b,d,t+1,cand);}
   }rec(0,0,0,all^(1<<x));
 }return D;
}
function solve(D,maxNodes=Infinity){
 const n=15,V=Array.from({length:n},(_,i)=>i),left=[1,10,0,4],ban=new Uint16Array(n),rows=new Uint16Array(n),types=new Int8Array(n).fill(-1),pop=new Uint8Array(16);
 for(let m=1;m<16;m++)pop[m]=pop[m&(m-1)]+1;
 let nodes=0;
 function search(depth){
   if(++nodes>maxNodes)throw maxNodes;if(depth===n)return {rows:Array.from(rows),types:Array.from(types)};
   const free=V.filter(x=>types[x]<0),counts=new Uint8Array(16),sets=free.map(x=>{let active=0;const arr=D[x].map((choices,k)=>{
     if(!left[k])return []; const vals=choices.filter(m=>!(m&ban[x]));if(vals.length)active|=1<<k;return vals;});counts[active]++;return {x,arr,active};});
   if(counts[0])return null;
   // Hall capacity tests and their equality case. In a tight set all slots are reserved for vertices supported entirely there.
   const closed=[];for(let a=1;a<15;a++){
     let cap=0,num=0;for(let k=0;k<4;k++)if(a>>k&1)cap+=left[k];for(let b=a;b;b=(b-1)&a)num+=counts[b];
     if(num>cap)return null;if(num===cap&&num)closed.push(a);
   }
   let best=null,degree=Infinity;
   for(const s of sets){let allowed=s.active;for(let a of closed)if(s.active&~a)allowed&=~a;
     let cnt=0;for(let k=0;k<4;k++)if(allowed>>k&1)cnt+=s.arr[k].length;if(!cnt)return null;
     if(cnt<degree){best={...s,allowed};degree=cnt;}
   }
   const x=best.x;for(let k=0;k<4;k++)if(best.allowed>>k&1)for(let m of best.arr[k]){
     left[k]--;types[x]=k;rows[x]=m;
     for(let b=m;b;b&=b-1)ban[31-Math.clz32(b&-b)]|=1<<x;
     const res=search(depth+1);if(res)return res;
     for(let b=m;b;b&=b-1)ban[31-Math.clz32(b&-b)]^=1<<x;
     left[k]++;types[x]=-1;
   }return null;
 }
 try{const witness=search(0);return {status:witness?'SAT':'UNSAT',nodes,witness};}catch(e){if(e!==maxNodes)throw e;return {status:'UNKNOWN',nodes};}
}module.exports={markedDomains,solve};
