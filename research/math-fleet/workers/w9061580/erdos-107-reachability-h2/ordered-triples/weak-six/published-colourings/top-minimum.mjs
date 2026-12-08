import {reverseTable} from '../gluing.mjs';
function minimumTop(n,table) {
  const m=n*(n-1)/2,src=m,sink=m+1,N=m+2
  const pair=(a,b)=>b*(b-1)/2+a,S=Array.from({length:n},()=>Array.from({length:n},()=>Array(n)))
  let ptr=0
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)S[a][b][c]=Number(table[ptr++])
  if(ptr!==table.length)throw Error('length')
  const capacity=new Int32Array(N*N)
  const put=(i,j,w)=>{if(i!==j)capacity[N*i+j]+=w}
  for(let a=0;a<n;a++){
    const three=[[],[]]
    for(let i=a+1;i<n;i++)for(let j=i+1;j<n;j++){
      const s=S[a][i][j];three[s].push(pair(i,j))
      for(let k=j+1;k<n;k++)if(S[i][j][k]===s){
        const p=pair(j,k)
        for(let t=a+1;t<n;t++){const r=pair(a,t);if(s)put(p,r,1);else put(r,p,1)}
        for(let t=k+1;t<n;t++)if(S[j][k][t]===s){
          if(s)put(pair(k,t),sink,1)
          else put(src,pair(k,t),1)
        }
      }
    }
    for(const i of three[1])for(const j of three[0])put(i,j,1)
  }
  const residual=Int32Array.from(capacity),level=new Int16Array(N),at=new Int16Array(N),queue=new Int16Array(N)
  function layer(){
    level.fill(-1);level[src]=0;queue[0]=src;let size=1
    for(let k=0;k<size;k++){
      const i=queue[k]
      for(let j=0;j<N;j++)if(level[j]<0&&residual[N*i+j]){level[j]=level[i]+1;queue[size++]=j}
    }
    return level[sink]>=0
  }
  function send(i,limit){
    if(i===sink)return limit
    for(;at[i]<N;at[i]++){
      const j=at[i],k=N*i+j
      if(level[j]===level[i]+1&&residual[k]){
        const delta=send(j,Math.min(limit,residual[k]))
        if(delta){residual[k]-=delta;residual[N*j+i]+=delta;return delta}
      }
    }
    return 0
  }
  let value=0
  while(layer()){
    at.fill(0)
    for(let z=send(src,0x3fffffff);z;z=send(src,0x3fffffff))value+=z
  }
  let cut=0
  for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(level[i]>=0&&level[j]<0)cut+=capacity[N*i+j]
  if(cut!==value)throw Error('cut-flow mismatch')
  let word='',q=0
  for(let a=0;a<=n;a++)for(let b=a+1;b<=n;b++)for(let c=b+1;c<=n;c++)word+=c===n?String(Number(level[pair(a,b)]>=0)):table[q++]
  return {value,word}
}


function chainProfile(n,table){
 const T=new Uint8Array(n**3);let index=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)T[(a*n+b)*n+c]=Number(table[index++]);
 if(index!==table.length)throw Error('wrong triple count');
 const profile=[0,0,0,0,0],states=2*n*n,prev=new Int32Array(states),next=new Int32Array(states);
 for(let a=0;a<n;a++){
  const totals=Array.from({length:7},()=>new Int32Array(2*n));prev.fill(0);
  for(let b=a+1;b<n;b++){const p=(a*n+b)*2;prev[p]=prev[p+1]=1;totals[2][2*b]=totals[2][2*b+1]=1}
  for(let len=3;len<=6;len++){
   next.fill(0);for(let i=a;i<n;i++)for(let j=i+1;j<n;j++){
    const p=2*(n*i+j);if(!prev[p]&&!prev[p+1])continue;
    for(let k=j+1;k<n;k++){const color=T[(n*i+j)*n+k],count=prev[p+color];next[2*(n*j+k)+color]+=count;totals[len][2*k+color]+=count}
   }
   prev.set(next);
  }
  for(let b=a+1;b<n;b++)for(let len=2;len<=6;len++)profile[len-2]+=totals[len][2*b+1]*totals[8-len][2*b];
 }
 return profile;
}
function publicClasses(n,table,masks){
 const triple=new Uint16Array(n**3),small=new Uint16Array(16**3),coords=[];let at=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)triple[(a*n+b)*n+c]=at++;
 for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++){small[(a*16+b)*16+c]=coords.length;coords.push([a,b,c])}
 const rev=coords.map(([a,b,c])=>small[((15-c)*16+(15-b))*16+15-a]);
 const complement=t=>t.replace(/[01]/g,x=>x==='0'?'1':'0');
 const counts=new Map;
 for(const mask of masks){
  const v=Array.from({length:n},(_,i)=>i).filter(i=>Math.floor(mask/2**i)%2);
  if(v.length!==16)throw Error('mask size');
  const bits=coords.map(([a,b,c])=>table[triple[(v[a]*n+v[b])*n+v[c]]]),f=bits.join(''),r=rev.map(i=>bits[i]).join('');
  const choices=[f,r,complement(f),complement(r)],key=choices.reduce((lo,s)=>s<lo?s:lo);
  const found=counts.get(key);if(found)found.multiplicity++;else counts.set(key,{key,mask,operation:choices.indexOf(key),multiplicity:1});
 }
 return [...counts.values()];
}
function analyzeClasses(n,source,masks){
 const classes=publicClasses(n,source,masks),rows=[];let min=Infinity;const examples=[];
 for(const q of classes){
  const scores=[];for(const bits of [q.key,reverseTable(16,q.key)]){
   const result=minimumTop(16,bits),profile=chainProfile(17,result.word);
   if(profile.reduce((s,x)=>s+x,0)!==result.value)throw Error('chain-profile and minimum cut disagree');
   if(result.value===0)examples.push({mask:q.mask,operation:q.operation,parent:bits,table:result.word,profile});
   min=Math.min(min,result.value);scores.push(result.value);
  }
  rows.push([q.mask,q.operation,q.multiplicity,...scores]);
 }
 return {n,subsetCount:masks.length,classes:classes.length,min,rows,zeroExamples:examples};
}

export {analyzeClasses,chainProfile,publicClasses};
