function signedCover(orbits,representatives,cap=3000000){
 const n=orbits.length,W=Math.ceil(n/32),R=representatives.length;
 const ids=Array(117).fill(-1);representatives.forEach((v,i)=>ids[v]=i);
 const weight=Array.from({length:R},()=>Array.from({length:4},()=>new Uint32Array(W)));
 const loads=[],comp=Array.from({length:n},()=>new Uint32Array(W)),pencils=[];
 for(let i=0;i<n;i++){
  const count=Array(R).fill(0),bits=[];
  for(const row of orbits[i]){
   const b=new Uint32Array(4);
   for(const t of row){b[t>>>5]|=1<<(t&31);if(ids[t]>=0)count[ids[t]]++;}
   bits.push(b);
  }
  pencils.push(bits);const ls=[];for(let k=0;k<R;k++)if(count[k]){ls.push([k,count[k]]);weight[k][count[k]][i>>>5]|=1<<(i&31);}
  loads.push(ls);
 }
 function pop(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24;}
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  let good=true;outer:for(const a of pencils[i])for(const b of pencils[j]){
   if(pop(a[0]&b[0])+pop(a[1]&b[1])+pop(a[2]&b[2])+pop(a[3]&b[3])>1){good=false;break outer;}
  }
  if(good){comp[i][j>>>5]|=1<<(j&31);comp[j][i>>>5]|=1<<(i&31);}
 }
 let visits=0,cut=false;const demand=Array(R).fill(3),solutions=[],chosen=[];
 function dfs(av){
  if(visits>=cap){cut=true;return;}visits++;
  if(chosen.length===13){if(demand.some(d=>d))throw Error('leaf');solutions.push([...chosen]);return;}
  let size=0;for(const u of av)size+=pop(u);
  if(size<13-chosen.length)return;
  let best=-1,slack=Infinity;
  for(let k=0;k<R;k++)if(demand[k]){
   let residual=-demand[k];for(let e=1;e<=demand[k];e++){const wt=weight[k][e];let t=0;for(let h=0;h<W;h++)t+=pop(av[h]&wt[h]);residual+=e*t;}
   if(residual<0)return;if(residual<slack){best=k;slack=residual;}
  }
  let i=-1;
  for(let e=demand[best];e&&i<0;e--)for(let h=0;h<W&&i<0;h++){
   const u=av[h]&weight[best][e][h];if(u)i=32*h+31-Math.clz32(u&-u);
  }
  if(i<0)throw Error('branch');
  const next=av.map((v,h)=>v&comp[i][h]);const ls=loads[i];
  for(const [k,m] of ls){demand[k]-=m;for(let e=demand[k]+1;e<=3;e++)for(let h=0;h<W;h++)next[h]&=~weight[k][e][h];}
  chosen.push(i);dfs(next);chosen.pop();for(const [k,m] of ls)demand[k]+=m;
  if(slack&&!cut){const other=av.slice();other[i>>>5]&=~(1<<(i&31));dfs(other);}
 }
 const av=new Uint32Array(W);for(let i=0;i<n;i++)av[i>>>5]|=1<<(i&31);
 dfs(av);return {n,visits,cut,solutions};
}

module.exports={signedCover};
