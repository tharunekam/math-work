'use strict';
function alternateDomains(word){
 const n=15,V=Array.from({length:n},(_,i)=>i),adj=V.map(()=>new Uint16Array(n)),dom=V.map(()=>[[],[],[],[]]),all=32767;let j=0;
 for(let a of V)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)if(word[j++]==='1'){
   for(const [x,y,z] of [[a,b,c],[b,c,a],[c,a,b]]){adj[x][y]|=1<<z;adj[x][z]|=1<<y;}
 }
 for(let x of V){
  const L=adj[x],f=dom[x];
  function independent(mask,avail,k,edge){
    if(k>=4){if(!edge)f[k-4].push(mask);else if(k===6)f[3].push(mask);if(k===6)return;}
    while(avail){const b=avail&-avail;avail^=b;const a=31-Math.clz32(b);independent(mask|b,avail&~L[a],k+1,edge);}
  }
  independent(0,all^(1<<x),0,false);
  for(let a of V)for(let b=a+1;b<n;b++)if((L[a]>>b)&1){const mask=1<<a|1<<b;independent(mask,all&~((1<<x)|mask|L[a]|L[b]),2,true);}
 }
 return dom;
}
function conflict(dom,counts=[1,10,1,3],max=Infinity){
 const V=Array.from({length:15},(_,i)=>i),ban=new Uint16Array(15),mem=V.map(()=>new Map),signs=[1,0,2,4],goal=counts[0]+counts[2]*2+counts[3]*4;
 const classes=Array.from({length:16},(_,v)=>[v&1,0,v>>1&1,v>>2]),active=new Uint8Array(16*16);const picks=new Int8Array(16*16);
 if(counts[0]!==1||counts[2]>1||counts[3]>3)throw Error('capacity');let nodes=0,leaves=0;
 function choices(x,m){
   let s=mem[x].get(m);if(s)return s;s=dom[x].map(arr=>{for(const t of arr)if(!(t&m))return t;return -1;});mem[x].set(m,s);return s;
 }
 function rec(){
   if(++nodes>max)throw max;
   const options=V.map(i=>choices(i,ban[i]));active.fill(0);active[0]=1;
   for(let x=0;x<15;x++)for(let v=0;v<16;v++)if(active[16*x+v])for(let k=0;k<4;k++){
     if(options[x][k]<0||(k!==1&&classes[v][k]>=counts[k]))continue;
     const t=16*(x+1)+v+signs[k];if(!active[t]){active[t]=1;picks[t]=k;}
   }
   let v=16*15+goal;if(!active[v]){leaves++;return null;}
   const rows=Array(15),types=Array(15);for(let x=14;x>=0;x--){let k=picks[v];types[x]=k;rows[x]=options[x][k];v-=16+signs[k];}
   let a=-1,b=-1,rank=-1;
   for(let x=0;x<15;x++)for(let y=x+1;y<15;y++)if((rows[x]>>y&1)&&(rows[y]>>x&1)){
     const u=choices(x,ban[x]|1<<y),v=choices(y,ban[y]|1<<x);
     let w=(u[types[x]]===-1?4:0)+(v[types[y]]===-1?4:0)+u.filter(v=>v<0).length+v.filter(u=>u<0).length;
     if(w>rank){a=x;b=y;rank=w;}
   }
   if(a<0)return {rows,types};
   ban[a]|=1<<b;const ans=rec();ban[a]^=1<<b;if(ans)return ans;
   ban[b]|=1<<a;const alt=rec();ban[b]^=1<<a;return alt;
 }
 try{const witness=rec();return {status:witness?'SAT':'UNSAT',nodes,leaves,witness};}
 catch(e){if(e!==max)throw e;return {status:'UNKNOWN',nodes,leaves};}
}
module.exports={alternateDomains,conflict};
