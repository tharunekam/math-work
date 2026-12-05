// Exact two-board packing for a specified pair of orders on each board.
// Each rectangle slot may receive any label whose rank differs by at most r
// from its starting label. Threshold bits encode each slot's rank. For every
// possible threshold q, exactly n-q slots have rank at least q, which enforces
// a permutation without holding either inventory fixed. All chains in the two
// precedence orders yield width and height inequalities, including one free
// orientation bit per slot. Coordinates are reconstructed and every occupied
// cell is independently marked before a positive answer is returned.
import fs from "node:fs";
import {pathToFileURL} from "node:url";
import {initialOrder} from "./orient_sequence_pair.mjs";

export function reorderTwoBoards(boards,orders,sides,options={}){
 if (boards.length!==2 || sides.length!==2 || orders.length!==2 || sides.some(s=>!Number.isSafeInteger(s)||s<=0||s%2)) throw Error("expected two positive even square sides");
 const all=boards.flat(), K=all.map(t=>t[0]),n=K.length,pivot=boards[0].length,
  labels=K.slice().sort((a,b)=>a-b),rank=new Map(labels.map((k,j)=>[k,j]));
 if(rank.size!==n||boards.length!==2||sides.length!==2)throw Error("two disjoint inventories required");
 if(K.reduce((s,k)=>s+k*(k+1),0)!==sides[0]**2+sides[1]**2)throw Error("total area");
 for(let b=0;b<2;b++){const t=boards[b],N=t.length;if(t.some(([k,x,y,w,h])=>!Number.isSafeInteger(k)||k<1||!((w===k&&h===k+1)||(h===k&&w===k+1))))throw Error("invalid oblong");if(orders[b].length!==2||orders[b].some(arr=>arr.length!==N||new Set(arr).size!==N||arr.some(j=>!Number.isInteger(j)||j<0||j>=N)))throw Error("invalid sequence pair");}
 const radius=options.radius??1;if(!Number.isInteger(radius)||radius<0)throw Error("expected nonnegative rank displacement");
 const low=K.map(k=>Math.max(0,rank.get(k)-radius)),high=K.map(k=>Math.min(n-1,rank.get(k)+radius)),
  vars=K.map(()=>[]),group=labels.map(()=>[]),pref=[];
 let totalVars=0;
 for(let i=0;i<n;i++)for(let q=low[i]+1;q<=high[i];q++){const id=++totalVars;vars[i].push(id);group[q].push(id);pref.push(Number(rank.get(K[i])>=q));}
 const f=K.map((k,i)=>{pref.push(all[i][3]-k);return ++totalVars;});
 let rows=[],bad=false,dynamic=0;
 function push(lits,ws,bound){let w=ws.reduce((a,b)=>a+b,0);if(bound<0)bad=true;else if(w>bound)rows.push({lits,ws,bound,w});}
 function exact(lits,ws,v){push(lits,ws,v);push(lits.map(l=>-l),ws,ws.reduce((a,b)=>a+b,0)-v);}
 for(let i=0;i<n;i++)for(let j=1;j<vars[i].length;j++)push([-vars[i][j-1],vars[i][j]],[1,1],1);
 for(let q=1;q<n;q++){
  const sure=low.filter(v=>v>=q).length;exact(group[q],group[q].map(()=>1),n-q-sure);
 }
 // Triangular area identity for the first board follows from radius-bounded threshold variables.
 let fixed=0,areaLit=[],areaW=[];const tri=k=>k*(k+1)/2;
 for(let i=0;i<pivot;i++){fixed+=tri(labels[low[i]]);vars[i].forEach((l,t)=>{const q=low[i]+t+1;areaLit.push(l);areaW.push(tri(labels[q])-tri(labels[q-1]));});}
 if(sides[0]%2)throw Error("odd side");
 exact(areaLit,areaW,sides[0]**2/2-fixed);
 for(let b=0;b<2;b++){
  const base=b?pivot:0,count=boards[b].length,[A,B]=orders[b],r=new Int32Array(count),S=sides[b];
  B.forEach((j,p)=>r[j]=p);
  for(let d=0;d<2;d++){
   const successors=A.map((j,p)=>A.slice(p+1).filter(k=>d?r[k]<r[j]:r[k]>r[j])),at=new Int32Array(count),tail=new Int32Array(count),chain=[];
   A.forEach((j,p)=>at[j]=p);
   for(let p=count-1;p>=0;p--){const j=A[p];let z=0;for(let k of successors[p])z=Math.max(z,tail[k]);tail[j]=labels[high[base+j]]+1+z;}
   function visit(j,small,large){
    const i=base+j;small+=labels[low[i]];large+=labels[high[i]]+1;chain.push(i);
    if(large>S){
     const lits=[],weights=[];
     for(const h of chain){for(let t=0;t<vars[h].length;t++){let q=low[h]+t+1;lits.push(vars[h][t]);weights.push(labels[q]-labels[q-1]);}
      lits.push(d?-f[h]:f[h]);weights.push(1);}
     push(lits,weights,S-small);dynamic++;
    }
    for(let k of successors[at[j]])if(large+tail[k]>S)visit(k,small,large);
    chain.pop();
   }
   for(const j of A)if(tail[j]>S)visit(j,0,0);
  }
 }
 if(bad)return {result:"minimum_chain",nodes:0,rows:rows.length,dynamic};
 rows.sort((a,b)=>a.bound/a.w-b.bound/b.w||a.lits.length-b.lits.length);
 const weights=new Float64Array(totalVars);let nodes=0,limited=false,propagations=0;
 const start=new Int8Array(totalVars).fill(-1);
 function solve(x){
  if(++nodes>(options.cap??100000)){limited=true;return null;}
  for(;;){let changed=false;propagations++;
   for(const row of rows){
    let used=0,free=0,maxW=0;
    for(let j=0;j<row.lits.length;j++){const l=row.lits[j],v=x[Math.abs(l)-1],w=row.ws[j];if(v<0){free+=w;maxW=Math.max(maxW,w);}
     else if((l>0)===(v===1))used+=w;}
    const avail=row.bound-used;if(avail<0)return null;
    if(free>avail&&maxW>avail)for(let j=0;j<row.lits.length;j++){const l=row.lits[j],i=Math.abs(l)-1;if(x[i]<0&&row.ws[j]>avail){x[i]=Number(l<0);changed=true;}}
   }
   if(!changed)break;
  }
  weights.fill(0);let simple=true;
  for(const row of rows){let used=0,free=0,def=0,count=0;
   for(let j=0;j<row.lits.length;j++){const l=row.lits[j],i=Math.abs(l)-1,q=x[i],w=row.ws[j];if(q<0){free+=w;count++;if((l>0)===(pref[i]===1))def+=w;}else if((l>0)===(q===1))used+=w;}
   if(used+def>row.bound)simple=false;if(used+free<=row.bound)continue;
   const pressure=(used+def>row.bound?1.35:1)/(count+1)/(1+(row.bound-used)*count/free);
   for(let j=0;j<row.lits.length;j++){const i=Math.abs(row.lits[j])-1;if(x[i]<0)weights[i]+=pressure*row.ws[j]*count/free;}
  }
  if(simple)return x.map((q,i)=>q<0?pref[i]:q);
  let next=-1,score=-1;for(let i=0;i<totalVars;i++)if(x[i]<0&&weights[i]>score){next=i;score=weights[i];}
  if(next<0)return null;
  for(const v of [pref[next],1-pref[next]]){const y=x.slice();y[next]=v;const a=solve(y);if(a||limited)return a;}
  return null;
 }
 const model=solve(start);
 if(!model)return {result:limited?"limited":"infeasible",nodes,propagations,rows:rows.length,dynamic};
 const q=K.map((k,i)=>labels[low[i]+vars[i].reduce((s,v)=>s+model[v-1],0)]),orient=f.map(l=>model[l-1]);
 if(new Set(q).size!==n||q.some((k,i)=>Math.abs(rank.get(k)-rank.get(K[i]))>radius))throw Error("permutation");
 const result=[];
 for(let b=0;b<2;b++){const S=sides[b],nn=boards[b].length,base=b?pivot:0,[A,B]=orders[b],r=new Int32Array(nn),dx=new Float64Array(nn),dy=new Float64Array(nn),T=[];
  B.forEach((j,p)=>r[j]=p);for(let p=0;p<nn;p++){const j=A[p],k=q[base+j],v=orient[base+j],w=k+v,h=k+1-v;let x=0,y=0;
   for(let u=0;u<p;u++){const i=A[u];if(r[i]<r[j])x=Math.max(x,dx[i]);else y=Math.max(y,dy[i]);}
   dx[j]=x+w;dy[j]=y+h;T.push([k,x,y,w,h]);
  }
  const cells=new Uint8Array(S*S);for(const [k,x,y,w,h] of T){if(x+w>S||y+h>S)throw Error("bounds");for(let y0=y;y0<y+h;y0++)for(let x0=x;x0<x+w;x0++)if(cells[y0*S+x0]++)throw Error("overlap");}
  if(cells.includes(0))throw Error("coverage");result.push(T);
 }
 return {result:"witness",boards:result,nodes,propagations,rows:rows.length,dynamic};
}
if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
 const d=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 const orders=d.orders??d.boards.map(t=>[initialOrder(t,false),initialOrder(t,true)]);
 console.log(JSON.stringify(reorderTwoBoards(d.boards,orders,d.sides,d.options)));
}
