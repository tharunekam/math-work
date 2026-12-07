function testFlag(word,index,z,D,markedSingle,nodesLimit=1000000){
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
  for(let i=0;i<n;i++)if(markedSingle>>i&1)local[ids[z][i]]=1;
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

function scan(words,flags,e){const n=15,P=1<<n,pc=new Uint8Array(P);for(let i=1;i<P;i++)pc[i]=pc[i>>1]+(i&1);
 const result={positive:0,freeWitnesses:0,tests:0,nodes:0,any:null,degreeUpper:{}};
 for(const [ordinal,l] of flags.trimEnd().split('\n').entries()){const a=l.split('\t');if(!a[7])continue;result.positive++;
  const w=words[+a[0]],z=+a[1],D=+a[2],W=(P-1)^(1<<z),link=Array(n).fill(0);let d=0,t=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(w[t++]==='1'&&(i===z||j===z||k===z)){let [u,v]=[i,j,k].filter(x=>x!==z);link[u]|=1<<v;link[v]|=1<<u;d++;}
  d+=14+pc[D];result.degreeUpper[d]=(result.degreeUpper[d]||0)+1;
  const need=81-d,possible=W^D;for(let x=possible;x;x=(x-1)&possible){if(pc[x]!==need)continue;let good=true;for(let m=x;m;m&=m-1){let y=m&-m;if(link[31-Math.clz32(y)]&x){good=false;break;}}if(!good)continue;result.freeWitnesses++;
   const h=testFlag(w,ordinal,z,D,x);result.tests++;result.nodes+=h.nodes;if(h.exists){result.any={ordinal,e,z,D,x,d,col:h.colors};return result;}
  }
 }
 return result;
}
const fs=require('node:fs');const words=fs.readFileSync(process.argv[2],'utf8').trim().split(/\s+/);const flags=fs.readFileSync(process.argv[3],'utf8');console.log(JSON.stringify(scan(words,flags,+process.argv[4]),null,2));
