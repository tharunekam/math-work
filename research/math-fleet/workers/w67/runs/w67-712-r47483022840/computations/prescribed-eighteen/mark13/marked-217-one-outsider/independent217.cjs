'use strict';
const {system}=require('./restoration.cjs');
function independent217(word){
 const F=system(12,word),q=F.points.length,W=Array.from({length:12},(_,i)=>i),wanted=140-q,all=[];
 const pc=new Uint8Array(2048);for(let i=1;i<2048;i++)pc[i]=1+pc[i&(i-1)];let nodes=0;
 for(const z of W){const U=W.filter(i=>i!==z),pairs=[],shift=Array.from({length:11},()=>Array(11).fill(0n)),link=[];
 for(let i=0;i<11;i++)for(let j=i+1;j<11;j++){const b=1n<<BigInt(pairs.length);pairs.push([i,j,b]);shift[i][j]=shift[j][i]=b;if(F.bits[1<<z|1<<U[i]|1<<U[j]])link.push([i,j,b]);}
 const triangles=[];for(let i=0;i<11;i++)for(let j=i+1;j<11;j++)for(let k=j+1;k<11;k++)if(F.bits[1<<U[i]|1<<U[j]|1<<U[k]])triangles.push(shift[i][j]|shift[j][k]|shift[k][i]);
 let independent=0;
 for(let d=0;d<2048;d++){const holes=link.filter(([i,j])=>(d>>i&1)&&(d>>j&1));if(!holes.length)independent=Math.max(independent,pc[d]);if(pc[d]-holes.length!==wanted)continue;
  const hidden=holes.reduce((m,x)=>m|x[2],0n),present=((1n<<55n)-1n)^hidden,clauses=triangles.filter(m=>(m&hidden)===0n),singles=U.map((_,i)=>i).filter(i=>!(d>>i&1));
  for(let rec=0;rec<(1<<Math.max(0,singles.length-1));rec++){const sp=Array(11).fill(3);for(const[j,i]of singles.entries())sp[i]=j===0||((rec>>(j-1))&1)?1:2;
   let R=0n,B=0n;for(const[i,j,b]of link){if(b&hidden)continue;const common=sp[i]&sp[j];if(common===1)B|=b;if(common===2)R|=b;}
   function solve(red,blue){nodes++;let repeat=true;while(repeat){repeat=false;for(const m of clauses){
    if((m&red)===m||(m&blue)===m)return;
    for(let side=0;side<2;side++){const set=side?blue:red,other=side?red:blue;if(m&set)continue;const v=m&~other;if((v&(v-1n))===0n){if(side)blue|=v;else red|=v;repeat=true;}}
   }}
   const free=present&~(red|blue);if(!free){const C=new Uint8Array(66);for(let i=0;i<11;i++)C[F.index[1<<z|1<<U[i]]]=sp[i];for(const[i,j,b]of pairs)C[F.index[1<<U[i]|1<<U[j]]]=red&b?1:blue&b?2:0;all.push([z,C.join('')]);return;}
   const v=free&-free;solve(red|v,blue);solve(red,blue|v);
   }solve(R,B);
  }
 }
 if(independent>wanted)throw Error('exceptional slack at centre '+z);
 }
 all.sort((a,b)=>a[0]-b[0]||a[1].localeCompare(b[1]));return {nodes,flags:all};
}
module.exports={independent217};
