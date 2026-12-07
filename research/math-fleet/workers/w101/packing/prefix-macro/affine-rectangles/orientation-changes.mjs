import { verifyBoard } from "./interval-rays.mjs";
function orientationModel(board,joinEndpoints=false,targetSide=board.h){
 const {w,h,tiles}=board;
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
 const norm=row=>{let g=0n;for(let a of row)g=gcd(g,a);if(g>1n)for(let i=0;i<row.length;i++)row[i]/=g;return row};
 let faces=[],tf=[];
 for(const [k,x,y,W,H] of tiles){const n=faces.length;faces.push([0,x,y,y+H],[0,x+W,y,y+H],[1,y,x,x+W],[1,y+H,x,x+W]);tf.push([n,n+1,n+2,n+3])}
 const pp=faces.map((_,i)=>i),find=i=>pp[i]===i?i:pp[i]=find(pp[i]),union=(i,j)=>{pp[find(i)]=find(j)};
 for(let i=0;i<faces.length;i++)for(let j=0;j<i;j++){let [li,v,a,b]=faces[i],[lj,u,c,d]=faces[j];let q=Math.min(b,d)-Math.max(a,c);if(li===lj&&v===u&&(q>0||joinEndpoints&&q===0||v===0||li===0&&v===w||li===1&&v===h))union(i,j)}
 let map=new Map();const ix=faces.map((_,i)=>{let v=find(i);if(!map.has(v))map.set(v,map.size);return map.get(v)}),cols=map.size,mat=[];

 const n=tiles.length,L=cols+n+1;
 function row(pairs,target,constant=0){
  const z=Array(L).fill(0n);for(const [i,c]of pairs)z[ix[i]]+=BigInt(c);
  if(target!==null)z[cols+target]=1n;z[L-1]=BigInt(constant);mat.push(z);
 }
 for(let i=0;i<n;i++){const [l,r,b,t]=tf[i];row([[r,1],[l,-1],[t,-1],[b,1]],i);}
 for(const [dir,value,outside]of [[0,0,0],[1,0,0],[1,h,targetSide]])row([[faces.findIndex(f=>f[0]===dir&&f[1]===value),1]],null,outside);
 let rank=0;const piv=[];
 for(let c=0;c<cols;c++){
  const p=mat.findIndex((z,i)=>i>=rank&&z[c]!==0n);if(p<0)continue;
  [mat[p],mat[rank]]=[mat[rank],mat[p]];
  for(let i=0;i<mat.length;i++)if(i!==rank&&mat[i][c]!==0n){
   const a=mat[rank][c],b=mat[i][c],g=gcd(a,b);mat[i]=norm(mat[i].map((v,j)=>a/g*v-b/g*mat[rank][j]));
  }
  piv.push(c);rank++;
 }
 if(rank<cols)return {nullity:cols-rank};
 function form(den,numerators){
  let g=den<0n?-den:den;for(const v of numerators)g=gcd(g,v);
  if(!g)g=1n;if(den<0n)g=-g;
  const d=Number(den/g),coeff=numerators.map(v=>Number(v/g));
  if(!Number.isSafeInteger(d)||coeff.some(v=>!Number.isSafeInteger(v))||coeff.reduce((n,k)=>n+Math.abs(k),0)>Number.MAX_SAFE_INTEGER/4)throw Error("coefficient bound");
  return [d,...coeff];
 }
 const coordinates=mat.slice(0,rank).map((z,i)=>form(z[piv[i]],z.slice(cols)));
 const equalities=mat.slice(rank).map(z=>form(0n,z.slice(cols)));
 const wf=coordinates[ix[faces.findIndex(f=>f[0]===0&&f[1]===w)]].slice();
 wf[wf.length-1]-=targetSide*wf[0];wf[0]=0;equalities.unshift(wf);
 return {coordinates,equalities,faceMap:tf.map(r=>r.map(j=>ix[j])),n};
}
export function varyOrientations(board,maxLabel,joinEndpoints=false,targetSide=board.h){
 const model=orientationModel(board,joinEndpoints,targetSide);if(!model.coordinates)return model;
 const {n,coordinates,equalities,faceMap}=model;
 if(n>30)throw Error("bounded orientation mask width");
 const left=n>>1,right=n-left,main=equalities[0],zero=main.slice(1,-1).every(q=>q===0);
 const letters=Array.from({length:n},(_,i)=>2**i);
 function signedPart(bits,offset,length,form){
  let s=0;for(let j=0;j<length;j++)s+=(bits&(1<<j)?1:-1)*form[offset+j+1];return s;
 }
 const groups=new Map();for(let i=0;i<2**left;i++){
  const k=signedPart(i,0,left,main);if(!groups.has(k))groups.set(k,[]);groups.get(k).push(i);
 }
 let exteriorCompatible=0,integral=0,positive=0;const answers=new Map(),original=board.tiles.reduce((a,q,i)=>a+(q[3]>q[4]?letters[i]:0),0);
 let originalRecovered=false;
 for(let high=0;high<2**right;high++){
  const want=-main.at(-1)-signedPart(high,left,right,main);
  for(const low of groups.get(want)||[]){
   exteriorCompatible++;const signs=low+high*2**left;
   const value=f=>{let s=f.at(-1);for(let i=0;i<n;i++)s+=(signs&letters[i]?1:-1)*f[i+1];return s;};
   if(equalities.slice(1).some(e=>value(e)!==0))continue;
   const v=[];let fail=false;for(const c of coordinates){const x=value(c);if(x%c[0]){fail=true;break;}v.push(x/c[0]);}if(fail)continue;integral++;
   const tiles=faceMap.map(([l,r,b,t])=>[Math.min(v[r]-v[l],v[t]-v[b]),v[l],v[b],v[r]-v[l],v[t]-v[b]]);
   if(!verifyBoard(targetSide,targetSide,tiles))continue;
   if(signs===original&&targetSide===board.w&&targetSide===board.h){if(JSON.stringify(tiles)!==JSON.stringify(board.tiles))throw Error("source layout mismatch");originalRecovered=true;}
   if(tiles.some(q=>q[0]>maxLabel))continue;positive++;
   let mask=tiles.reduce((v,r)=>v|(1n<<BigInt(r[0]-1)),0n).toString(16);
   if(!answers.has(mask))answers.set(mask,{mask,side:targetSide,tiles,signs});
  }
 }
 if(targetSide===board.w&&targetSide===board.h&&!originalRecovered)throw Error("seed orientation missing");
 return {n,joinEndpoints,exteriorCompatible,integral,positive,squares:[...answers.values()]};
}
