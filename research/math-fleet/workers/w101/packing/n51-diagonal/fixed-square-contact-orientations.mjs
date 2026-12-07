// Enumerate integer reorientations that preserve the incidence of the supplied
// straight, positive-length contacts in a fixed outside square. Every valid
// output is checked for containment, nonoverlap and area, independently of the
// matrix rank or the orientation of the source. The numeric meet-in-the-middle
// stage runs only after bounding the exact integer elimination coefficients.
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {edgeSystem} from "./signed_squared_square_lifts.mjs";
function matchableInventories(rows, ids, variableCount, tileCount, targets) {
  const abs = x => x < 0n ? -x : x;
  function gcd(a,b) {
    a=abs(a); b=abs(b);
    while (b) [a,b]=[b,a%b];
    return a;
  }
  const intervals=[];
  for (let i=0; i<tileCount; ++i) {
    const [l,r,b,t]=ids.slice(4*i,4*i+4);
    const endpoints=[[r,1n],[l,-1n],[t,1n],[b,-1n]];
    let denominator=1n;
    for (const [j] of endpoints) {
      const d=abs(rows[j][j]);
      denominator=denominator/gcd(denominator,d)*d;
    }
    const coefficients=Array(tileCount+1).fill(0n);
    for (const [j,sign] of endpoints) {
      const scale=sign*(denominator/rows[j][j]);
      for (let s=0; s<=tileCount; ++s)
        coefficients[s]+=scale*rows[j][variableCount+s];
    }
    // For an oblong k, twice k is width + height - 1.
    const centre=coefficients[tileCount]-denominator;
    const radius=coefficients.slice(0,tileCount).reduce((a,x)=>a+abs(x),0n);
    intervals.push([centre-radius,centre+radius,2n*denominator]);
  }
  return targets.filter(labels=>{
    if (labels.length!==tileCount) return false;
    const edges=intervals.map(([lo,hi,den])=>labels.flatMap((k,j)=>{
      const point=BigInt(k)*den;
      return lo<=point && point<=hi ? [j] : [];
    }));
    const assigned=Array(tileCount).fill(-1);
    function augment(tile,visited) {
      for (const label of edges[tile]) {
        if (visited[label]) continue;
        visited[label]=true;
        if (assigned[label]<0 || augment(assigned[label],visited)) {
          assigned[label]=tile;
          return true;
        }
      }
      return false;
    }
    return edges.every((_,tile)=>augment(tile,Array(tileCount).fill(false)));
  });
}
export function fixedFrame(side,tiles,limit,joinedCrossings,options={}) {
 const {sourceSide=side,targets=null}=options;
 const {ids,bound,coord}=edgeSystem(sourceSide,tiles,joinedCrossings);
 const n=coord.length,T=tiles.length;
 function constraint(terms,sign,constant=0) {
   const row=Array(n+T+1).fill(0n);
   for(const [i,val] of terms)row[i]+=BigInt(val);
   if(sign!==null)row[n+sign]=1n;
   row[n+T]=BigInt(constant);
   return row;
 }
 const rows=[constraint([[bound[0],1]],null),constraint([[bound[1],1]],null),
   constraint([[bound[2],1]],null,side),constraint([[bound[3],1]],null,side)];
 for(let i=0;i<T;i++){
   const [l,r,b,t]=ids.slice(4*i,4*i+4);
   rows.push(constraint([[r,1],[l,-1],[b,1],[t,-1]],i));
 }
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 let rank=0;
 for(let j=0;j<n;j++){
   let v=rank;while(v<rows.length&&!rows[v][j])v++;
   if(v===rows.length)continue;
   [rows[v],rows[rank]]=[rows[rank],rows[v]];
   for(let i=0;i<rows.length;i++){
     if(i===rank||!rows[i][j])continue;
     const a=rows[rank][j],b=rows[i][j];
     const next=rows[i].map((x,k)=>a*x-b*rows[rank][k]);
     const d=next.reduce(gcd,0n);
     rows[i]=d>1n?next.map(x=>x/d):next;
   }
   rank++;
 }
 if(rank!==n){
   if(rank+1!==n || !targets)return {status:"flexible",rank,variables:n};
   const pivotColumns=rows.slice(0,rank).map(row=>row.slice(0,n).findIndex(x=>x!==0n));
   const freeColumn=Array.from({length:n},(_,i)=>i).find(i=>!pivotColumns.includes(i));
   if(freeColumn===undefined || pivotColumns.some(i=>i<0))throw Error("Missing free contact coordinate");
   const freeCoordinateValues=[];
   for(let value=0;value<=side;value++){
     const resolved=Array(n);
     for(let j=0;j<rank;j++){
       const row=rows[j].slice();
       row[n+T]-=row[freeColumn]*BigInt(value);
       row[freeColumn]=0n;
       resolved[pivotColumns[j]]=row;
     }
     const freeRow=Array(n+T+1).fill(0n);
     freeRow[freeColumn]=1n;
     freeRow[n+T]=BigInt(value);
     resolved[freeColumn]=freeRow;
     const possible=matchableInventories(resolved,ids,n,T,targets);
     if(possible.length)freeCoordinateValues.push({value,possible});
   }
   return {status:freeCoordinateValues.length?"flexible":"interval-incompatible",
     rank,variables:n,freeColumn,freeCoordinateValues};
 }
 const feasible=targets ? matchableInventories(rows,ids,n,T,targets) : null;
 if (feasible && !feasible.length) return {status:"interval-incompatible",rank,variables:n};
 const wanted=feasible ? new Set(feasible.map(labels=>labels.reduce((m,k)=>m|(1n<<BigInt(k-1)),0n).toString(16))) : null;
 const den=rows.map((r,i)=>i<n?Number(r[i]):0),rhs=rows.map(r=>r.slice(n).map(Number));
 if(den.some(x=>!Number.isSafeInteger(x))||rhs.some(r=>r.reduce((a,x)=>a+Math.abs(x),0)>=2**48))
   throw Error("Numeric precision bound exceeded");
 const dimensions=den.map((d,i)=>Math.abs(d)!==1&&rhs[i].some(x=>x)?i:-1).filter(i=>i>=0);
 function key(b,negative){return dimensions.map(i=>{const x=negative?-b[i]:b[i],d=Math.abs(den[i]);return d?((x%d)+d)%d:x}).join(",")}
 function half(start,count,visit) {
   let b=rhs.map(r=>(start===0?r[T]:0)-r.slice(start,start+count).reduce((a,x)=>a+x,0));
   for(let j=0;j<2**count;j++){
     const gray=j^(j>>1);
     if(j){const d=j&-j,k=start+31-Math.clz32(d),scale=(gray&d)?2:-2;for(let i=0;i<b.length;i++)b[i]+=scale*rhs[i][k];}
     visit(gray,b);
   }
 }
 const split=Math.floor(T/2),left=new Map(),witnesses=new Map();
 half(0,split,(g,b)=>{const k=key(b,false);if(!left.has(k))left.set(k,[]);left.get(k).push([g,b.slice(0,n)])});
 let matched=0,geometries=0;
 half(split,T-split,(right,b)=>{
   for(const [first,a] of left.get(key(b,true))||[]){
     matched++;
     const z=a.map((x,i)=>(x+b[i])/den[i]);
     if(z.some(x=>!Number.isInteger(x)||x<0||x>side))continue;
     let mask=0n,area=0,boxes=[];
     for(let i=0;i<T;i++){
       const [l,r,bot,top]=ids.slice(4*i,4*i+4),x=z[l],y=z[bot],w=z[r]-x,h=z[top]-y;
       const k=Math.min(w,h);
       if(k<1||k>limit||Math.abs(h-w)!==1||x+w>side||y+h>side){boxes=null;break;}
       const bit=1n<<BigInt(k-1);
       if(mask&bit||boxes.some(([,X,Y,W,H])=>x<X+W&&X<x+w&&y<Y+H&&Y<y+h)){boxes=null;break;}
       area+=w*h;mask|=bit;boxes.push([k,x,y,w,h]);
     }
     if(!boxes||area!==side*side)continue;
     geometries++;
     const id=mask.toString(16);
     if((!wanted||wanted.has(id))&&!witnesses.has(id))witnesses.set(id,{signs:[first,right],tiles:boxes});
   }
 });
 return {status:"rigid",rank,variables:n,signedMatches:matched,geometries,witnesses};
}
if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const input=JSON.parse(readFileSync(process.argv[2],"utf8"));
  const cap=Number(process.argv[3]??48);
  const r=fixedFrame(input.side,input.tiles,cap);
  if(r.witnesses&&!r.witnesses.has(input.mask))throw Error("Source failed its fixed-frame replay");
  console.log(JSON.stringify({...r,witnesses:r.witnesses?[...r.witnesses]:null}));
}
