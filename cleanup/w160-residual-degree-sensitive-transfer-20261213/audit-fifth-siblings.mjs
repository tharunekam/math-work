import {readFileSync} from 'node:fs';
function audit(pair,graph,fourth,res){
 const ck=(b,m)=>{if(!b)throw Error(m)},sum=a=>a.reduce((x,y)=>x+y,0n),abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),frac=(n,d)=>{ck(d>0n,"denominator");let g=gcd(n,d);return [n/g,d/g]},add=([a,b],[c,d])=>frac(a*d+b*c,b*d);
 const det=A=>A.length===0?1n:sum(A[0].map((x,j)=>(j%2?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j)))));
 const rows=pair.split("\n").flatMap(line=>{let m=line.match(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/);return m?[{n:BigInt(m[1]),cap:m[2].split(",").map((x,i)=>BigInt(x)+BigInt(m[3].split(",")[i]))}]:[]});
 ck(rows.length===524,"rows");
 const pending=new Set();for(const parent of fourth.unresolved){const q=new Set(parent.pieces.map(x=>x.q));for(const v of q)for(let s=0;s<4;s++){const k=4*Math.floor(v/4)+s;if(!q.has(k))pending.add(parent.ids.join(",")+":"+k)}}
 let areaChecks=0,faceChecks=0,stationary=0,vertexChecks=0,matrixChecks=0,completeFourth=0,targets=0,weighted=0;
 function triangle(q){let verts=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];for(let k=4;k>=0;k--){const i=Math.floor(q/4**k)%4,[a,b,c]=verts,ab=a.map((v,j)=>v+b[j]),bc=b.map((v,j)=>v+c[j]),ac=a.map((v,j)=>v+c[j]),twice=x=>x.map(v=>2n*v);verts=[[twice(a),ab,ac],[ab,twice(b),bc],[ac,bc,twice(c)],[ab,bc,ac]][i]}return verts}
 for(const t of res.results){ck(pending.delete(t.ids.join(",")+":"+t.q4),"unknown/duplicate sibling");targets++;ck(t.pieces.length<=4&&new Set(t.pieces.map(p=>p.q)).size===t.pieces.length,"pieces");if(t.pieces.length===4)completeFourth++;
 const original=t.ids.map(i=>rows[i]),D0=2n*original.reduce((x,r)=>x*r.n,1n),D=32n*D0;
 for(const piece of t.pieces){ck(Number.isInteger(piece.q)&&Math.floor(piece.q/4)===t.q4,"fifth index");ck(new Set(piece.order).size===16&&piece.order.every(i=>Number.isInteger(i)&&i>=0&&i<16),"permutation");
 const C=triangle(piece.q).map(v=>Array.from({length:16},(_,j)=>sum(v.map((a,i)=>a*original[i].cap[j]*(D0/original[i].n)))));let area=[0n,1n],pre=[0n,0n,0n];for(const j of piece.order){for(let i=0;i<3;i++)pre[i]+=C[i][j];ck(!pre.every(v=>2n*v===D),"identical half prefix")}
 const seen=new Set();
 for(const leaf of piece.leaves){ck(!seen.has(leaf.pivot),"duplicate pivot");seen.add(leaf.pivot);const pos=piece.order.indexOf(leaf.pivot);ck(pos>=0,"pivot");const xs=leaf.barycentric.map(x=>x.map(BigInt));ck(xs.length>0,"polygon");
 for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++)for(let k=j+1;k<xs.length;k++)ck(det([xs[i],xs[j],xs[k]])>=0n,"orientation");
 const verts=xs.map(x=>{ck(x.length===3&&x.every(a=>a>=0n)&&sum(x)>0n,"barycentric");const d=D*sum(x),c=Array.from({length:16},(_,j)=>sum(C.map((r,i)=>x[i]*r[j]))),h=Array(16).fill(0n);for(const j of piece.order.slice(0,pos))h[j]=c[j];h[leaf.pivot]=d/2n-sum(h);ck(sum(c)===d&&2n*sum(h)===d&&h.every((a,j)=>a>=0n&&a<=c[j]),"feasibility");vertexChecks++;return {d,h,o:c.map((v,j)=>v-h[j])}});
 const fans=Array.from({length:Math.max(1,xs.length-2)},(_,i)=>[0,Math.min(i+1,xs.length-1),Math.min(i+2,xs.length-1)]);ck(JSON.stringify(fans)===JSON.stringify(leaf.fans.map(f=>f.ids)),"fan");
 for(const fan of leaf.fans){let pts=fan.ids.map(i=>xs[i]);area=add(area,frac(abs(det(pts)),pts.reduce((a,x)=>a*sum(x),1n)));let w;if(fan.mode===0)w=[1n,0n];else if(fan.mode===1)w=[0n,1n];else{w=fan.mode.map(BigInt);ck(w.length===2&&w.every(v=>v>0n),"weights");weighted++}
 const vs=fan.ids.map(i=>verts[i]);const M=vs.map(a=>vs.map(b=>w[0]*(a.d*b.d-25n*sum(graph.edges.flatMap(([i,j])=>[a.h[i]*b.h[j],a.h[j]*b.h[i]])))+w[1]*(a.d*b.d-25n*sum(graph.edges.flatMap(([i,j])=>[a.o[i]*b.o[j],a.o[j]*b.o[i]])))));ck(JSON.stringify(M.map(r=>r.map(String)))===JSON.stringify(fan.slack),"matrix");matrixChecks++;
 for(let mask=1;mask<8;mask++){const I=[0,1,2].filter(i=>mask&(1<<i)),A=I.map(i=>[...I.map(j=>M[i][j]),-1n]);A.push([...I.map(()=>1n),0n]);const d=det(A);faceChecks++;if(!d)continue;const nums=A[0].map((_,j)=>det(A.map((r,i)=>r.map((x,k)=>k===j?(i===I.length?1n:0n):x))));if(nums.slice(0,-1).every(x=>x*d>0n)){stationary++;ck(nums.at(-1)*d>=0n,"negative stationary face")}}
 }
 }ck(area[0]===area[1],"area coverage");areaChecks++;
 }
 }
 ck(pending.size===0&&targets===res.targets&&areaChecks===res.quarters&&completeFourth===res.completeFourth,"totals");
 return {targets,completeFourth,areaChecks,vertexChecks,matrixChecks,faceChecks,stationary,weighted};
}
const [p,g,f,r]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));console.log(JSON.stringify(audit(p,JSON.parse(g),JSON.parse(f),JSON.parse(r)),null,2));
