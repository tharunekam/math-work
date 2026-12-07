function safeOldFlags(n,e,alpha,words){
 const N=1<<n,pop=new Uint8Array(N);for(let i=1;i<N;i++)pop[i]=pop[i&(i-1)]+1;
 const flags=[],groupCounts={};let centres=0,independentNodes=0;
 for(const [index,word]of words.entries()){
   const g=Array.from({length:n},()=>new Uint16Array(n));let i=0;
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,i++)if(word[i]==="1"){
     g[a][b]|=1<<c;g[b][a]|=1<<c;g[a][c]|=1<<b;g[c][a]|=1<<b;g[b][c]|=1<<a;g[c][b]|=1<<a;}
   for(let z=0;z<n;z++){
     const found=new Map(),V=N-1^(1<<z);
     function grow(D,matched,left){
       found.set(D,pop[matched]/2);
       for(let m=left;m;m&=m-1){const p=m&-m,v=31-Math.clz32(p),adj=D&g[z][v];
         if(pop[adj]===1&&!(adj&matched))grow(D|p,matched|p|adj,m^p);
       }
     }
     function independent(S,left){
       independentNodes++;
       if(pop[S]===alpha){grow(S,0,V^S);return;}
       for(let m=left;m;m&=m-1){if(pop[S]+pop[m]<alpha)break;const p=m&-m,v=31-Math.clz32(p);independent(S|p,(m^p)&~g[z][v]);}
     }
     independent(0,V);if(found.size)centres++;
     for(const [D,k]of [...found.entries()].sort((x,y)=>x[0]-y[0])){flags.push([index,z,D,k]);groupCounts[k]=(groupCounts[k]||0)+1;}
   }
 }
 return {e,n,alpha,centres,independentNodes,groupCounts,flags};
}
"use strict";
// A stabilizer-chain transversal. Every automorphism fixing 0,...,i-1
// sends i to exactly one listed target. Once a transporter to that target
// is removed, it fixes 0,...,i, proving the generators complete.
function ordinaryGroup(word,z=-1,D=0,n=15){
 const degree=Array(n).fill(0),co=Array.from({length:n},()=>new Uint8Array(n)),edge=new Uint8Array(1<<n);
 let bit=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,bit++)
  if(word[bit]==="1"){edge[1<<a|1<<b|1<<c]=1;degree[a]++;degree[b]++;degree[c]++;
   for(const [x,y]of [[a,b],[a,c],[b,c]]){co[x][y]++;co[y][x]++;}}
 const type=Array.from({length:n},(_,v)=>[v===z?2:D>>v&1,degree[v]].join(","));
 let col=type;
 for(let r=0;r<n;r++){
   const key=col.map((s,v)=>s+":"+col.map((t,w)=>t+"."+co[v][w]).sort().join(","));
   const lookup=new Map([...new Set(key)].sort().map((s,i)=>[s,String(i)]));
   const next=key.map(s=>lookup.get(s));
   const refined=next.some((v,i)=>next.some((w,j)=>v!==w&&col[i]===col[j]));
   col=next;if(!refined)break;
 }
 const compatible=col.map(s=>col.map((c,j)=>c===s?j:-1).filter(j=>j>=0));
 const generators=[],sizes=[];let nodes=0;
 function find(fixed,from,to){
   if(col[from]!==col[to])return null;
   const values=new Int8Array(n).fill(-1),mapped=[];
   let occupied=0;
   function fits(x,y){
     if((occupied>>y&1)||col[x]!==col[y])return false;
     for(let j=0;j<mapped.length;j++){
       const a=mapped[j],A=values[a];if(co[x][a]!==co[y][A])return false;
       for(let k=0;k<j;k++){
         const b=mapped[k],B=values[b];
         if(edge[1<<x|1<<a|1<<b]!==edge[1<<y|1<<A|1<<B])return false;
       }
     }
     return true;
   }
   function set(x,y){values[x]=y;mapped.push(x);occupied|=1<<y;}
   for(let i=0;i<fixed;i++)set(i,i);
   if(!fits(from,to))return null;set(from,to);
   function extend(){
     nodes++;
     if(mapped.length===n)return Array.from(values);
     let choose=-1,domain=null;
     for(let x=0;x<n;x++)if(values[x]<0){
       const candidates=compatible[x].filter(y=>fits(x,y));
       if(!candidates.length)return null;
       if(domain===null||candidates.length<domain.length){choose=x;domain=candidates;}
     }
     for(const y of domain){
       set(choose,y);const answer=extend();if(answer)return answer;
       mapped.pop();values[choose]=-1;occupied&=~(1<<y);
     }
     return null;
   }
   return extend();
 }
 let order=1n;
 for(let i=0;i<n;i++){
   let reachable=1;
   for(const t of compatible[i])if(t>i){const p=find(i,i,t);if(!p)continue;
     if(p.some((v,x)=>x<i&&v!==x)||p[i]!==t||new Set(p).size!==n)throw Error("transversal");
     for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)
       if(edge[1<<a|1<<b|1<<c]!==edge[1<<p[a]|1<<p[b]|1<<p[c]])throw Error("invalid symmetry");
     if(z>=0&&(p[z]!==z || p.some((v,x)=>(D>>x&1)!==(D>>v&1))))throw Error("flag symmetry");
     reachable++;generators.push(p);
   }
   sizes.push(reachable);order*=BigInt(reachable);
 }
 return {n,generators,sizes,order:String(order),searchNodes:nodes};
}
function flagOrbits(word,flags,n=15){
 const h=ordinaryGroup(word,-1,0,n),index=new Map(flags.map(([z,D],i)=>[z+":"+D,i]));
 const mark=new Int32Array(flags.length).fill(-1),orbits=[];
 function move(D,p){let j=0;for(let x=0;x<n;x++)if(D>>x&1)j|=1<<p[x];return j;}
 for(let i=0;i<flags.length;i++)if(mark[i]<0){
   const queue=[i];mark[i]=i;
   for(let j=0;j<queue.length;j++){
     const [z,D]=flags[queue[j]];
     for(const p of h.generators){
       const k=index.get(p[z]+":"+move(D,p));if(k===undefined)throw Error("flag not preserved");
       if(mark[k]<0){mark[k]=i;queue.push(k);}
     }
   }
   const [z,D]=flags[i],stab=ordinaryGroup(word,z,D,n);
   if(BigInt(h.order)!==BigInt(stab.order)*BigInt(queue.length))throw Error("orbit-stabilizer");
   orbits.push({representative:i,members:queue.sort((a,b)=>a-b),stabilizer:stab});
 }
 return {group:h,orbits};
}

function colourOrbits(colors,stabilizer,n=15){
 const pairs=[],id=Array.from({length:n},()=>Array(n).fill(-1));
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){id[a][b]=id[b][a]=pairs.length;pairs.push([a,b]);}
 const idWord=new Map(colors.map((v,i)=>[v,i]));if(idWord.size!==colors.length)throw Error("duplicate colouring");
 const pairPerm=stabilizer.generators.map(p=>{
   const t=Array(pairs.length);pairs.forEach(([a,b],j)=>t[id[p[a]][p[b]]]=j);return t;
 });
 const flag=new Int32Array(colors.length).fill(-1),classes=[];
 for(let i=0;i<colors.length;i++)if(flag[i]<0){
   const queue=[i];flag[i]=i;
   for(let j=0;j<queue.length;j++)for(const t of pairPerm){
     const source=colors[queue[j]];let out="";
     for(let k=0;k<t.length;k++)out+=source[t[k]];
     const h=idWord.get(out);if(h===undefined)throw Error("generator not closed");
     if(flag[h]<0){queue.push(h);flag[h]=i;}
   }
   classes.push([i,queue.length]);
 }
 const lengths=new Map(classes),marked=[];
 for(const [i,n]of classes){
   const opposite=colors[i].replace(/[01]/g,x=>x==="1"?"0":"1"),target=idWord.get(opposite);
   if(target===undefined)throw Error("missing root interchange");
   const j=flag[target];if(i>j)continue;
   if(lengths.get(j)!==n)throw Error("root-interchange orbit");
   marked.push({colour:colors[i],orderedOrbit:n,pairOrbit:n*(i===j?1:2),rootExchange:i===j});
 }
 if(marked.reduce((s,v)=>s+v.pairOrbit,0)!==colors.length)throw Error("lost colourings");
 return {ordered:classes.length,unordered:marked.length,exchange:marked.filter(x=>x.rootExchange).length,representatives:marked};
}

"use strict";
function genericColours(n,word,duplicates,omissions,emit,limit=1000000) {
  const pairs=[],id=Array.from({length:n},()=>Array(n).fill(-1)),ordinary=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j]);}
  let bit=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++,bit++)
    if(word[bit]==="1")ordinary.push([i,j,k]);
  const marks=new Int8Array(pairs.length);for(const[a,b]of duplicates)marks[id[a][b]]=2;for(const[a,b]of omissions)marks[id[a][b]]=-2;
  const raw=[],opp=pairs.map(()=>[]);
  for(const [a,b,c]of ordinary){
    const face=[id[a][b],id[a][c],id[b][c]];
    if(face.some(v=>marks[v]===-2))continue;
    const free=face.filter(v=>marks[v]===0);
    if(free.length<2)throw Error("two marked spokes on occupied triple");
    if(free.length===2){const[x,y]=free;opp[x].push(y);opp[y].push(x);}
    else raw.push(free);
  }
  const named=new Int16Array(pairs.length);let vars=0;
  for(let i=0;i<pairs.length;i++)if(marks[i]===0&&!named[i]){
    named[i]=++vars;
    const q=[i];for(let j=0;j<q.length;j++)for(const x of opp[q[j]]){
      if(named[x]===named[q[j]])return {count:"0",nodes:0,variables:vars};
      if(!named[x]){named[x]=-named[q[j]];q.push(x);}
    }
  }
  const clauses=[];
  for(const p of raw){
    const c=Array.from(new Set(p.map(i=>named[i])));
    if(c.some(x=>c.includes(-x)))continue;
    clauses.push(c,c.map(v=>-v));
  }
  let nodes=0;
  function sum(v){
    if(++nodes>limit)throw Error("partial");
    for(;;){
      let chosen=null,changed=false;
      for(const clause of clauses){
        const open=[];let trueLit=false;
        for(const lit of clause){const val=v[Math.abs(lit)];
          if(!val)open.push(lit);else if(val===(lit>0?1:-1)){trueLit=true;break;}}
        if(trueLit)continue;
        if(open.length===0)return 0n;
        if(open.length===1){const t=open[0];v[Math.abs(t)]=t>0?1:-1;changed=true;}
        else if(!chosen||open.length<chosen.length)chosen=open;
      }
      if(changed)continue;
      if(!chosen){
        const free=[];
        for(let i=1;i<=vars;i++)if(!v[i])free.push(i);
        function finish(j){
          if(j<free.length){const s=free[j];v[s]=1;finish(j+1);v[s]=-1;finish(j+1);v[s]=0;return;}
          let out="";
          for(let p=0;p<marks.length;p++){
            if(marks[p]===2)out+="D";
            else if(marks[p]===-2)out+="X";
            else {const u=named[p];out+=v[Math.abs(u)]*(u>0?1:-1)>0?"1":"0";}
          }
          emit(out);
        }
        finish(0);
        return 1n<<BigInt(free.length);
      }
      const p=Math.abs(chosen[0]),left=v.slice(),right=v.slice();
      left[p]=1;right[p]=-1;
      return sum(left)+sum(right);
    }
  }
  try{const count=sum(new Int8Array(vars+1));return {count:String(count),nodes,variables:vars};}
  catch(e){if(e.message!=="partial")throw e;return {count:null,nodes,variables:vars};}
}
function buildMarkedOld15(word,z,colour){
 const n=13,edges=[],W=[];let p=0,k=0;
 for(let x=0;x<n;x++){if(x!==z)edges.push(3|1<<(x+2));for(let y=x+1;y<n;y++){const col=colour[p++],t=1<<(x+2)|1<<(y+2);
   if(col==="D"||col==="1")edges.push(t|1);if(col==="D"||col==="0")edges.push(t|2);
   for(let w=y+1;w<n;w++)if(word[k++]==="1")edges.push(t|1<<(w+2));
 }}
 if(edges.length!==269)throw Error('incorrect full15 size');return edges;
}
module.exports={safeOldFlags,flagOrbits,colourOrbits,genericColours,buildMarkedOld15};
