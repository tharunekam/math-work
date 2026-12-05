import {writeFileSync} from "node:fs";
function grayBoard(points,norm){
 let N=points.length;if(N>26)throw Error("board too large for mask traversal");let dist=points.map(p=>points.map(q=>norm(p[0]-q[0],p[1]-q[1]))),distances=[...new Set(dist.flat())].filter(z=>z).sort((a,b)=>b-a),F=Array(distances[0]+1).fill(0),out={board:N,legal:0,by_size:{},worst:null,exception_count:0,rare_failures:0},active=0,n=0;
 for(let k=1;k<2**N;k++){let j=31-Math.clz32(k&-k),flag=1<<j,delta=active&flag?-1:1;active^=flag;n+=delta;
  for(let u=active&(~flag);u;u&=u-1){let v=31-Math.clz32(u&-u);F[dist[j][v]]+=delta}
  if(n<5)continue;out.legal++;let pos=0,rare=0,second=0;
  for(const d of distances){if(F[d]){pos++;if(F[d]<=n){rare++;if(rare===2){second=pos;break}}}}
  if(rare<2){out.rare_failures++;second=1000}
  if(second>3)out.exception_count++;
  const z=out.by_size[n]??={set_count:0,max_rank:0,ranks:{}};z.set_count++;z.ranks[second]=(z.ranks[second]||0)+1;
  if(second>z.max_rank){z.max_rank=second;z.witness={mask:active,sites:points.filter((p,i)=>active&(1<<i)),descending_pairs:distances.filter(v=>F[v]).map(v=>[v,F[v]])}}
  if(!out.worst||second>out.worst.max_rank)out.worst={n,max_rank:second,...z.witness}
 }
 return out
}
const hex=[],rect=[];
for(let x=-2;x<=2;x++)for(let y=-2;y<=2;y++)if(Math.abs(x+y)<=2)hex.push([x,y]);
for(let x=0;x<5;x++)for(let y=0;y<4;y++)rect.push([x,y]);
writeFileSync(process.argv[2],JSON.stringify([grayBoard(hex,(x,y)=>x*x+x*y+y*y),grayBoard(rect,(x,y)=>x*x+y*y)])+"\n");
