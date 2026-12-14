import {readFileSync} from 'node:fs';
function audit(pair,graph,res,old,first,third){
 const ck=(b,m)=>{if(!b)throw Error(m)},sum=a=>a.reduce((x,y)=>x+y,0n),abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
 const frac=(n,d)=>{ck(d>0n,"denominator");const g=gcd(n,d);return [n/g,d/g]},add=([a,b],[c,d])=>frac(a*d+b*c,b*d);
 const rows=pair.split("\n").flatMap(line=>{let m=line.match(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/);return m?[{n:BigInt(m[1]),cap:m[2].split(",").map((x,i)=>BigInt(x)+BigInt(m[3].split(",")[i]))}]:[]});
 const det=A=>A.length===0?1n:sum(A[0].map((x,j)=>(j%2?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j)))));
 const pending=new Map(third.unresolved.map(w=>[w.ids.join(","),w]));
 let areaChecks=0,faceChecks=0,stationary=0,vertexChecks=0,matrixChecks=0,weighted=0,complement=0,forward=0;
 const units=[[[2,0,0],[1,1,0],[1,0,1]],[[1,1,0],[0,2,0],[0,1,1]],[[1,0,1],[0,1,1],[0,0,2]],[[1,1,0],[0,1,1],[1,0,1]]];
 const quarters=units.flatMap(A=>units.map(B=>B.map(row=>[0,1,2].map(j=>row.reduce((s,x,i)=>s+x*A[i][j],0)))));
 const thirds=quarters.flatMap(A=>units.map(B=>B.map(row=>[0,1,2].map(j=>row.reduce((s,x,i)=>s+x*A[i][j],0)))));const fourths=thirds.flatMap(A=>units.map(B=>B.map(row=>[0,1,2].map(j=>row.reduce((s,x,i)=>s+x*A[i][j],0)))));const secondMap=new Map(old.unresolved.map(w=>[w.ids.join(','),w]));const firstMap=new Map(first.unresolved.map(w=>[w.ids.join(','),w]));let piecesChecked=0,missing=0;
 for(const parent of [...res.witnesses,...res.unresolved]){
  const prior=pending.get(parent.ids.join(","));ck(prior&&pending.delete(parent.ids.join(",")),"duplicate/outside prior remainder");const previous=new Set(prior.pieces.map(x=>x.q)),prev2=secondMap.get(parent.ids.join(',')),prev1=firstMap.get(parent.ids.join(","));ck(!!prev1&&!!prev2,"ancestors");const previous2=new Set(prev2.pieces.map(x=>x.q));const previous1=new Set(prev1.pieces.map(x=>x.q));const needed=Array.from({length:256},(_,i)=>i).filter(q=>!previous.has(Math.floor(q/4))&&!previous2.has(Math.floor(q/16))&&!previous1.has(Math.floor(q/64))).length;missing+=needed;
  ck(parent.pieces.length<=needed&&new Set(parent.pieces.map(x=>x.q)).size===parent.pieces.length,"distinct quarters");
  ck(res.witnesses.includes(parent)===(parent.pieces.length===needed),"complete classification");
  for(const piece of parent.pieces){ck(Number.isInteger(piece.q)&&piece.q>=0&&piece.q<256&&!previous.has(Math.floor(piece.q/4))&&!previous2.has(Math.floor(piece.q/16))&&!previous1.has(Math.floor(piece.q/64)),"subquarter index");const w={ids:parent.ids,...piece};
  ck(new Set(w.order).size===16&&w.order.every(i=>Number.isInteger(i)&&i>=0&&i<16),"order");
  const original=w.ids.map(i=>rows[i]),D0=2n*original.reduce((x,r)=>x*r.n,1n),D=16n*D0;const C=fourths[w.q].map(v=>({n:D,cap:Array.from({length:16},(_,j)=>sum(v.map((a,i)=>BigInt(a)*original[i].cap[j]*(D0/original[i].n))))}));let area=[0n,1n];
  const pre=[0n,0n,0n];for(const j of w.order){for(let i=0;i<3;i++)pre[i]+=C[i].cap[j];ck(!pre.every((v,i)=>2n*v===C[i].n),'identically half prefix');}
  const pivotSet=new Set();
  for(const leaf of w.leaves){
   ck(!pivotSet.has(leaf.pivot),"repeated pivot");pivotSet.add(leaf.pivot);
   const pos=w.order.indexOf(leaf.pivot),xs=leaf.barycentric.map(x=>x.map(BigInt));ck(pos>=0,"pivot");
   for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++)for(let k=j+1;k<xs.length;k++)ck(det([xs[i],xs[j],xs[k]])>=0n,'polygon orientation');
   const verts=xs.map(x=>{ck(x.every(a=>a>=0n)&&sum(x)>0n,"point");
    const d=D*sum(x),c=Array.from({length:16},(_,j)=>sum(C.map((r,i)=>x[i]*r.cap[j]*(D/r.n))));
    const h=Array(16).fill(0n);for(const j of w.order.slice(0,pos))h[j]=c[j];h[leaf.pivot]=d/2n-sum(h);
    ck(sum(c)===d&&2n*sum(h)===d&&h.every((a,j)=>a>=0n&&a<=c[j]),"feasibility");
    const other=c.map((v,i)=>v-h[i]);ck(2n*sum(other)===d&&other.every((v,i)=>v>=0n&&v<=c[i]),"complement feasibility");vertexChecks++;return {d,h,other};});
   const expected=Array.from({length:Math.max(1,xs.length-2)},(_,i)=>[0,Math.min(i+1,xs.length-1),Math.min(i+2,xs.length-1)]);
   ck(JSON.stringify(expected)===JSON.stringify(leaf.fans.map(f=>f.ids)),"fan");
   for(const fan of leaf.fans){
    const pts=fan.ids.map(i=>xs[i]);area=add(area,frac(abs(det(pts)),pts.reduce((a,x)=>a*sum(x),1n)));
    const vs=fan.ids.map(i=>verts[i]);let weights;
    if(fan.mode===0){weights=[1n,0n];forward++}else if(fan.mode===1){weights=[0n,1n];complement++}else{weights=fan.mode.map(BigInt);ck(weights.length===2&&weights.every(a=>a>0n),"weights");weighted++}
    const M=vs.map(a=>vs.map(b=>weights[0]*(a.d*b.d-25n*sum(graph.edges.flatMap(([i,j])=>[a.h[i]*b.h[j],a.h[j]*b.h[i]])))+weights[1]*(a.d*b.d-25n*sum(graph.edges.flatMap(([i,j])=>[a.other[i]*b.other[j],a.other[j]*b.other[i]])))));
    ck(JSON.stringify(M.map(r=>r.map(String)))===JSON.stringify(fan.slack),"matrix");matrixChecks++;
    for(let mask=1;mask<8;mask++){
      const I=[0,1,2].filter(i=>mask&(1<<i)),A=I.map(i=>[...I.map(j=>M[i][j]),-1n]);A.push([...I.map(()=>1n),0n]);
      const d=det(A);faceChecks++;if(!d)continue;
      const nums=A[0].map((_,j)=>det(A.map((r,i)=>r.map((x,k)=>k===j?(i===I.length?1n:0n):x))));
      if(nums.slice(0,-1).every(x=>x*d>0n)){stationary++;ck(nums.at(-1)*d>=0n,"negative stationary face")}
    }
   }
  }
  ck(area[0]===area[1],"area coverage "+w.ids+" "+area);areaChecks++;piecesChecked++;
 }}
 ck(pending.size===0,"partition incomplete");
 return {triangles:res.witnesses.length,missing,piecesChecked,areaChecks,vertexChecks,matrixChecks,faceChecks,stationary,forward,complement,weighted};
}
const [p,g,r,o,f,t]=process.argv.slice(2).map(x=>readFileSync(x,'utf8'));console.log(JSON.stringify(audit(p,JSON.parse(g),JSON.parse(r),JSON.parse(o),JSON.parse(f),JSON.parse(t)),null,2));
