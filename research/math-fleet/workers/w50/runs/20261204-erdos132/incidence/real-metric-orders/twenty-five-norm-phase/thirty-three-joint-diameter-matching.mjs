import {pathToFileURL} from "node:url";
import {localShapes,aggregate,unit} from "./two-large-digit-joint-partitions.mjs";
function solve(B,A,tiny,n=36){
 const da=A-13,db=B-13,L=n+1,total=[tiny,A,B].reduce((z,m)=>z+m*(m-1)/2,0),max=total-7*L,dmin=da+db,slack=max-dmin,full=slack===0;
 const b=localShapes(B,db,full),a=localShapes(A,da,full);a.push({w:[A],k:7,c:1,alloc:[[da]]});
 const received=[];let scalar=0;
 for(const z of b)for(const y of a)if(z.k===y.k)for(let two=0;two<=(tiny===2?1:0);two++){
 const rows=[...y.w,...z.w,...(two?[2]:[])].sort((a,b)=>a-b),E=rows.reduce((s,m)=>s+m*(m-1)/2,0),k=z.k,c=z.c;
 if(E<L*(k-1)+dmin||total-E<L*c||total-E>L*c+slack)continue;
 if(k>=2&&rows.reduce((s,m)=>s+Math.min(unit[m],Math.floor(3*m/2)),0)<L)continue;
 scalar++;if(!aggregate(k,rows,L,Math.min(max,E-(k-1)*L),L+slack))continue;
 received.push({bw:z.w,aw:y.w,two,k,c,E});
 }
 return {B,A,tiny,L,max,dmin,slack,scalar,rows:received};
}
function binaryRow(o,row,tp){function loc(w,need){const ans=[];function b(i,m,d,s,x){if(i===w.length){if(m>=need&&(x<=4||w.length===5&&x===5))ans.push({m,d,s,x});return;}const v=w[i],opts=v===1?[[0,0]]:v===2?[[0,0],[1,1]]:v===3?[[0,0],[1,1],[1,2]]:tp==='R'?[[1,1]]:[[2,3]];for(const [ma,ec]of opts)b(i+1,m+ma,d+ec,s+v*(v-1)/2-ec,x+Number(ec>0));}b(0,0,0,0,0);return ans;}
if(tp==='R'&&[row.bw,row.aw].some(w=>w.length>=4&&w.filter(x=>x===4).length>=2))return false;
const aa=loc(row.aw,o.A-13),bb=loc(row.bw,o.B-13);return aa.some(a=>bb.some(b=>a.s+b.s+row.two>=o.L&&a.d+b.d<=o.max));}
export {binaryRow};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
const results=[];for(const [B,A,tiny,n]of [[19,15,2,36],[18,16,2,36],[17,17,2,36],[19,16,1,36],[18,17,1,36],[19,16,1,39],[18,17,1,39],[19,16,1,40],[18,17,1,40]]){const o=solve(B,A,tiny,n),counts={},rem=[];for(const r of o.rows){counts[r.k]=(counts[r.k]||0)+1;if(r.k===1){if(r.bw.length>=11&&r.bw.filter(v=>v===2).length>=4)continue;if(r.bw.filter(v=>v===2).length>=6)continue;}
if(r.k===2&&!['P','R'].some(tp=>binaryRow(o,r,tp)))continue;
if(r.k===7&&B>=17)continue;rem.push(r);}
 if(rem.length)throw Error(JSON.stringify(rem));results.push({B,A,n,quota:o.L,scalar:o.scalar,afterAggregates:counts,remaining:rem.length});}console.log(JSON.stringify(results,null,2));
}
