"use strict";
function equalityFlags(e,words){
  const n=15,alpha=e===275?5:6,N=1<<n;
  const pop=new Uint8Array(N);
  for(let m=1;m<N;m++)pop[m]=pop[m&(m-1)]+1;
  const flags=[];
  const frequency={};
  for(let index=0;index<words.length;index++){
    const w=words[index],g=Array.from({length:n},()=>new Uint16Array(n));
    let k=0;
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,k++)if(w[k]==="1"){
        g[a][b]|=1<<c;g[a][c]|=1<<b;g[b][a]|=1<<c;g[b][c]|=1<<a;g[c][a]|=1<<b;g[c][b]|=1<<a;
    }
    for(let z=0;z<n;z++){
      let independent=0;
      for(let D=0;D<N;D++){
        if((D>>z&1)||pop[D]<alpha||pop[D]>2*alpha)continue;
        let incidences=0,ok=true;
        for(let p=D;p;p&=p-1){
          const i=31-Math.clz32(p&-p);
          const deg=pop[g[z][i]&D];
          if(deg>1){ok=false;break;}
          incidences+=deg;
        }
        if(!ok||pop[D]-incidences/2!==alpha)continue;
        flags.push([index,z,D,incidences/2]);
        frequency[incidences/2]=(frequency[incidences/2]||0)+1;
        if(!incidences)independent++;
      }
    }
  }
  return {alpha,types:words.length,flags,byMissing:frequency};
}
function testFlag(word,index,z,D,nodesLimit=1000000){
  const n=15,pairs=[],ids=Array.from({length:n},()=>Array(n).fill(-1));
  for(let x=0;x<n;x++)for(let y=x+1;y<n;y++){ids[x][y]=ids[y][x]=pairs.length;pairs.push([x,y]);}
  const local=new Int8Array(pairs.length),old=[];let j=0;
  for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)for(let w=y+1;w<n;w++,j++)if(word[j]==="1"){
    old.push([x,y,w]);
    if(x===z||y===z||w===z){
      const other=[x,y,w].filter(v=>v!==z);
      if(other.every(v=>(D>>v)&1))local[ids[other[0]][other[1]]]=-2;
    }
  }
  for(let w=0;w<n;w++)if(D>>w&1)local[ids[z][w]]=2;
  const clauses=[];
  for(const [a,b,c] of old){
    const t=[ids[a][b],ids[a][c],ids[b][c]];
    if(t.some(i=>local[i]===-2))continue;
    const normal=t.filter(i=>!local[i]);if(normal.length<2)throw Error("forced monochrome");
    clauses.push(normal);
  }
  const ordinary=local.findIndex(x=>x===0);local[ordinary]=1;
  let nodes=0;
  function solve(val){
    nodes++;
    if(nodes>nodesLimit)throw Error("budget");
    for(;;){
      const ranks=new Int16Array(val.length);let changed=false,unresolved=0;
      for(const clause of clauses)for(const hit of [1,-1]){
        let yes=false,available=0,unit=-1;
        for(const v of clause){if(val[v]===hit){yes=true;break;}
          if(!val[v]){available++;unit=v;}}
        if(yes)continue;
        unresolved++;if(!available)return null;
        if(available===1){val[unit]=hit;changed=true;}
        else for(const v of clause)if(!val[v])ranks[v]+=available===2?16:1;
      }
      if(!unresolved)return val;
      if(changed)continue;
      let best=-1;
      for(let i=0;i<val.length;i++)if(!val[i]&&(best<0||ranks[i]>ranks[best]))best=i;
      for(const sign of [1,-1]){
        let child=val.slice();child[best]=sign;const sol=solve(child);if(sol)return sol;
      }
      return null;
    }
  }
  const dirs=solve(local);
  if(!dirs)return {nodes,exists:false};
  return {nodes,exists:true,colors:Array.from(dirs,v=>v===2?"D":v===-2?"X":v<0?"0":"1").join("")};
}

"use strict";
function exactColourCount(word,z,D,limit=1000000) {
  const n=15,pairs=[],id=Array.from({length:n},()=>Array(n).fill(-1)),ordinary=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j]);}
  let bit=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++,bit++)
    if(word[bit]==="1")ordinary.push([i,j,k]);
  const marks=pairs.map(([i,j])=> (i===z&&(D>>j&1))||(j===z&&(D>>i&1)) ? 2 : 0);
  for(const [a,b,c]of ordinary){const t=[a,b,c].filter(v=>v!==z);
    if(t.length===2&&(D>>t[0]&1)&&(D>>t[1]&1))marks[id[t[0]][t[1]]]=-2;
  }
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
      if(!chosen){let unused=0;for(let i=1;i<=vars;i++)if(!v[i])unused++;return 1n<<BigInt(unused);}
      const p=Math.abs(chosen[0]),left=v.slice(),right=v.slice();
      left[p]=1;right[p]=-1;
      return sum(left)+sum(right);
    }
  }
  try{const count=sum(new Int8Array(vars+1));return {count:String(count),nodes,variables:vars};}
  catch(e){if(e.message!=="partial")throw e;return {count:null,nodes,variables:vars};}
}
function physicalMarked(n,word,z,colors,expected) {
 const edges=new Uint8Array(1<<(n+2));let t=0,k=0,m=0;
 function add(mask){if(edges[mask])throw Error("duplicate");edges[mask]=1;m++;}
 for(let a=0;a<n;a++){
   if(a!==z)add(3|1<<(a+2));
   for(let b=a+1;b<n;b++){
     const v=colors[k++],p=1<<(a+2)|1<<(b+2);
     if(v==="D"||v==="1")add(p|1);
     if(v==="D"||v==="0")add(p|2);
     if(!"D01X".includes(v))throw Error("invalid pair color");
     for(let c=b+1;c<n;c++)if(word[t++]==="1")add(p|1<<(c+2));
   }
 }
 if(m!==expected)throw Error("wrong size");
 let quads=0;
 for(let a=0;a<n+2;a++)for(let b=a+1;b<n+2;b++)for(let c=b+1;c<n+2;c++)for(let d=c+1;d<n+2;d++){
  const p=1<<a,q=1<<b,r=1<<c,s=1<<d;quads++;
  if(edges[p|q|r]&&edges[p|q|s]&&edges[p|r|s]&&edges[q|r|s])throw Error("four-set");
 }
 return quads;
}
if(typeof module!=="undefined"&&require.main===module){
  const fs=require("node:fs"),p=require("node:path"),cp=require("node:child_process");
  const repo=process.argv[2];
  if(!repo)throw Error("Usage: node census.js /path/to/math-work");
  const oids={274:"8fac6197c01e184b08e8e3ea4d1832b4155132d1",275:"30ed884ef24c8f95d9d9dcfa35dcf0fa00b55601"};
  for(const e of [274,275]){
    const words=cp.execFileSync("git",["-C",repo,"cat-file","blob",oids[e]],{encoding:"utf8"}).trim().split(/\s+/);
    const flags=equalityFlags(e,words).flags,record=fs.readFileSync(p.join(__dirname,"flags-"+e+".tsv"),"utf8").trimEnd().split("\n");
    if(flags.length!==record.length)throw Error("flag generation");
    let total=0n,quads=0;
    for(let j=0;j<flags.length;j++){
      const f=flags[j],i=f[0],z=f[1],D=f[2],fields=record[j].split("\t");
      if(!f.every((v,k)=>v===+fields[k]))throw Error("flag order");
      const valid=testFlag(words[i],i,z,D);
      const answer=exactColourCount(words[i],z,D);
      if(answer.count!==fields[4]||answer.nodes!==+fields[5]||valid.nodes!==+fields[6]||
         (valid.colors||"")!==(fields[7]||"")||valid.exists!==(answer.count!=="0"))throw Error("independent count");
      if(valid.exists)quads+=physicalMarked(15,words[i],z,valid.colors,399);
      total+=BigInt(answer.count);
    }
    if(total!==(e===274?36644n:534108n))throw Error("model-count mismatch");
    console.log(JSON.stringify({oldEdges:e,flags:flags.length,assignments:String(total),quadruples:quads}));
  }
}
