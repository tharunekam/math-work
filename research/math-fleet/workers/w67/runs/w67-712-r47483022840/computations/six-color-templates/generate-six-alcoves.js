"use strict";
function buildAlcoves(){
 const N=6,base=[1,2,3,4,5];
 function permutations(a){if(a.length===0)return [[]];return a.flatMap((k,i)=>permutations(a.filter((_,j)=>i!==j)).map(p=>[k,...p]));}
 function det(A){
   if(!A.length)return 1;if(A.length===1)return A[0][0];
   return A[0].reduce((s,v,j)=>s+(j%2?-1:1)*v*det(A.slice(1).map(row=>row.filter((_,k)=>k!==j))),0);
 }
 const cells=[];
 for(const seq of permutations(base)){
   if(seq.slice(1).filter((v,i)=>seq[i]>v).length!==2)continue;
   const p=[0,...seq,0],F=[0],inv=[0];
   for(let i=1;i<=5;i++){F.push(F[i-1]+Number(p[i-1]>p[i]));inv[p[i]]=i;}
   const rays=[],Y=[];for(let h=0;h<6;h++){
     const v=p.slice(1).map((r,j)=>{const l=p[j];return Number(l<r?l<=h&&h<r:h>=l||h<r);});
     if(v.reduce((s,x)=>s+x,0)!==3)throw Error("ray has wrong sum");
     rays.push(v);let t=0;Y.push([0,...v.slice(0,5).map(x=>t+=x)]);
   }
   const matrix=Y.slice(1).map(row=>row.slice(1).map((s,k)=>s-Y[0][1+k]));
   const orientation=det(matrix);if(Math.abs(orientation)!==1)throw Error("not unimodular");
   // [i,j,k] is the closed difference inequality y[j]-y[i] <= k.
   const facets=[];for(let h=0;h<6;h++){
     const i=inv[h],j=h===5?0:inv[h+1];
     facets.push([j,i,(h===5?1:0)+F[i]-F[j]]);
   }
   function evalGap(f,y){return f[2]+y[f[0]]-y[f[1]];}
   for(let h=0;h<6;h++)for(let k=0;k<6;k++)
      if(evalGap(facets[h],Y[k])!==Number(h===k))throw Error("ray-gap mismatch");
   cells.push({seq,rays,Y,facets,orientation});
 }
 const initial=[];for(let i=1;i<=5;i++)initial.push([i-1,i,1],[i,i-1,0]);
 initial.push([0,5,3],[5,0,-2]);
 const recip=([a,b,k])=>[b,a,-k],form=(row,y)=>y[row[1]]-y[row[0]]-row[2];
 const planes={};for(const c of cells)for(let z of c.facets){
   if(z[0]>z[1])z=recip(z);planes[z.join()]=z;
 }
 function shortest(rows,start,end){let dist=Array(6).fill(Infinity),paths=Array.from({length:6},()=>[]);dist[start]=0;
   for(let k=0;k<5;k++)for(let j=0;j<rows.length;j++){const [a,b,v]=rows[j];if(dist[a]+v<dist[b]){
     dist[b]=dist[a]+v;paths[b]=[...paths[a],j];}}
   return [dist[end],paths[end]];
 }
 const depths={},seen=new Set();let maxPath=0,internal=0;
 function split(S,rows,depth){
   if(S.length===1){
      const id=S[0],witness=cells[id].facets.map(([a,b,k])=>{
        const [d,path]=shortest(rows,a,b);if(d>k)throw Error("cell not implied by branch "+id);
        let sum=0,q=a;for(const j of path){if(rows[j][0]!==q)throw Error("bad path");sum+=rows[j][2];q=rows[j][1];}
        if(q!==b||sum>k)throw Error("broken Farkas certificate");maxPath=Math.max(maxPath,path.length);return path;
      });if(seen.has(id))throw Error("duplicated leaf");seen.add(id);depths[depth]=(depths[depth]||0)+1;return {id,witness};
   }
   let best;for(const v of Object.values(planes)){const left=[],right=[];let cut=true;
     for(const k of S){let vals=cells[k].Y.map(y=>form(v,y)),mn=Math.min(...vals),mx=Math.max(...vals);
       if(mx<=0&&mn<0)left.push(k);else if(mn>=0&&mx>0)right.push(k);else{cut=false;break;}}
     if(!cut||!left.length||!right.length)continue;const score=Math.max(left.length,right.length);
     if(!best||score<best.score)best={v,left,right,score};
   }if(!best)throw Error("no separating wall");
   internal++;return {v:best.v,left:split(best.left,[...rows,best.v],depth+1),
     right:split(best.right,[...rows,recip(best.v)],depth+1)};
 }
 const tree=split(cells.map((_,i)=>i),initial,0);
 if(seen.size!==66||cells.length!==66||internal!==65)throw Error("invalid leaf count");
 return {cells,initial,tree,depths,maxPath,internal};
}
const fs=require("node:fs"),{cells,initial,tree}=buildAlcoves();
fs.writeFileSync(process.argv[2]||"six-alcoves.json",JSON.stringify({schema:"six-alcoves-prefix-v1",cells,initial,tree})+"\n");
