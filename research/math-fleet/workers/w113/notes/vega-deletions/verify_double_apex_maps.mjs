import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
function verify(A,C){
 const V=A.map((_,i)=>i),bit=(s,i)=>(s>>i)&1,sub=(s,t)=>(s&t)===s,mask=vs=>vs.reduce((s,i)=>s|(1<<i),0);
 const T=Array.from({length:11},(_,i)=>V.slice(0,11).reduce((m,j)=>{
   const t=(k)=>k-5,adj=i<5&&j<5?Math.abs(i-j)>=2&&Math.abs(i-j)<=3:
     i>=5&&j>=5?[1,5].includes((t(i)-t(j)+6)%6):(t(Math.max(i,j))%3)===Math.floor(Math.min(i,j)/2);
   return m+(adj?1<<j:0);
 },0));
 if(!T.every((r,i)=>r===C.target_rows[i]&&r===(A[i]&2047)))throw Error('Target is not the literal double-apex deletion');
 for(const z of C.maximal){
  if(z.labels.length!==13||V.some(i=>bit(z.support,i)?!Number.isInteger(z.labels[i])||z.labels[i]<0||z.labels[i]>=11:z.labels[i]!==-1))throw Error('Invalid map');
  for(const i of V)for(const j of V)if(bit(z.support,i)&&bit(z.support,j)&&bit(A[i],j)&&!bit(T[z.labels[i]],z.labels[j]))throw Error('Original edge lost');
 }
 let yes=0,no=0;
 const base=mask(C.essential),L=mask(C.left),R=mask(C.right);
 for(let s=0;s<8192;s++){
  const mapped=C.maximal.some(z=>sub(s,z.support)), excluded=sub(base,s)&&!!(s&L)&&!!(s&R);
  if(mapped===excluded||excluded!==C.minimal_four_chromatic.some(z=>sub(z,s)))throw Error('Wrong exact classification');
  if(mapped)yes++;else no++;
 }
 if(yes!==8183||no!==9||C.maximal.length!==11)throw Error('Wrong counts');
 return {maps:C.maximal.length,mapped:yes,fourChromatic:no};
}
const g=readFileSync(process.argv[2],"utf8"),c=JSON.parse(readFileSync(process.argv[3],"utf8"));
if(createHash("sha256").update(g).digest("hex")!==c.source_graph_sha256)throw Error("Wrong original matrix");
const r=g.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
console.log(JSON.stringify(verify([...r.matchAll(/\| \d+ => (\d+)/g)].map(x=>+x[1]),c)));
