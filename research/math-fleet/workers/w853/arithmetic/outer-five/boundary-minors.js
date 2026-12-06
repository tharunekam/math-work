"use strict";
function permutations(k){const out=[];function visit(a,used){if(a.length===k){out.push(a);return;}for(let i=0;i<k;i++)if(!(used>>i&1))visit(a.concat(i),used|(1<<i));}visit([],0);return out;}
function workspace(k,T){
 const m=2*k,n=m+1+T,L=1<<m,coord=Array.from({length:m},(_,i)=>i<k?i:n-m+i),pop=new Uint8Array(L),groups=Array.from({length:m+1},()=>[]),W=Array(L);
 const fac=[1n];for(let i=1;i<=m;i++)fac.push(fac[i-1]*BigInt(i));W[0]=[1n];
 for(let u=0;u<L;u++){if(u){const bit=u&-u,i=31-Math.clz32(bit),p=pop[u^bit]+1;pop[u]=p;
  const a=BigInt(Math.abs(coord[i]-k)),b=BigInt(Math.abs(coord[i]-(n-k-1))),w=Array(p+1).fill(0n);
  for(let h=0;h<p;h++){w[h]+=b*W[u^bit][h];w[h+1]+=a*W[u^bit][h];}W[u]=w;}groups[pop[u]].push(u);}
 for(let u=0;u<L;u++)for(let a=0;a<W[u].length;a++)W[u][a]*=fac[a]*fac[pop[u]-a];
 return {k,m,n,L,coord,pop,groups,W};
}
function boundaryMinors(X,perm){
 const {k,m,n,L,coord,groups}=X,mat=coord.map(x=>coord.map(y=>{let d=Math.abs(x-y);if(d>=n-k)d=n-k+perm[d-(n-k)];return BigInt(d);}));
 const minors=Array.from({length:L},()=>Array(L));minors[0][0]=1n;
 for(let q=1;q<=m;q++)for(const u of groups[q]){
  const bit=u&-u,i=31-Math.clz32(bit),prev=minors[u^bit],here=minors[u],row=mat[i];
  for(const v of groups[q]){let s=0n;for(let b=v;b;b&=b-1){const z=b&-b,j=31-Math.clz32(z);s+=row[j]*prev[v^z];}here[v]=s;}
 }
 return minors;
}
function vertices(X,ref,alt){const {m,L,groups,W}=X,full=L-1,out=[];
 for(let p=0;p<=m;p++){
  const G=groups[p],inter=G.map(u=>{let w=Array(p+1).fill(0n);for(const v of G){let diff=alt[full^u][full^v]-ref[full^u][full^v];if(!diff)continue;
   for(let b=0;b<=p;b++)w[b]+=diff*W[v][b];}return w;});
  let vals=[];for(let a=0;a<=p;a++)for(let b=0;b<=p;b++){let s=0n;for(let i=0;i<G.length;i++)s+=W[G[i]][a]*inter[i][b];vals.push(s);}out.push(vals);
 }return out;
}
function census(k,Tmax=4*k,requested=null){
 const ps=requested||permutations(k),base=Array.from({length:k},(_,i)=>i),data=new Map();
 for(let T=0;T<=Tmax;T++){const X=workspace(k,T),ref=boundaryMinors(X,base);
  for(const p of ps){const key=p.join('');if(key===base.join(''))continue;const alt=boundaryMinors(X,p),z=vertices(X,ref,alt);
   if(!data.has(key))data.set(key,z.map(v=>v.map(()=>[])));const dest=data.get(key);z.forEach((r,i)=>r.forEach((x,j)=>dest[i][j].push(x)));
  }
 }
 return data;
}
function diagnose(data,k,shift=0){const result=[];for(const [perm,blocks] of data){let negativeVertices=0,negativeNewton=0,minimumAtStart=null,firstBad=null,examples=[];
 for(let p=0;p<blocks.length;p++)for(let i=0;i<blocks[p].length;i++){const a=Math.floor(i/(p+1)),b=i%(p+1),values=blocks[p][i];
  let neg=values.findIndex(v=>v<0n);if(neg>=0){negativeVertices++;if(examples.length<4)examples.push({p,a,b,T:neg,value:String(values[neg])});}
  let row=values.slice(shift,shift+2*k+p+1),j=0;while(row.length){if(row[0]<0n){negativeNewton++;if(!firstBad)firstBad={p,a,b,differenceOrder:j,value:String(row[0])};break;}const z=[];for(let i=1;i<row.length;i++)z.push(row[i]-row[i-1]);row=z;j++;}
 }result.push({perm,negativeVertices,negativeNewton,examples,firstBad});}return result;}
module.exports={permutations,workspace,boundaryMinors,vertices,census,diagnose};