/* Visit exact affine equality patterns of the thirteen symbolic lengths. */
'use strict';
const {rows,reduce,norm,extend}=require('./affine-flats');
function enumerate(bound=4){
 const a=rows(),d=a.map(x=>a.map(y=>norm(x.map((t,j)=>t-y[j]))));
 const out=[],visited=Array(14).fill(0);
 function dig(i,base,reps,w){
  visited[i]++;
  if(i===a.length){out.push({w:w.join(''),b:base,n:reps.length});return;}
  let forced=-1;for(let k=0;k<reps.length;k++)if(reduce(d[i][reps[k]],base).every(x=>x===0)){forced=k;break;}
  if(forced>=0){dig(i+1,base,reps,[...w,forced]);return;}
  if(reps.length<bound)dig(i+1,base,[...reps,i],[...w,reps.length]);
  for(let k=0;k<reps.length;k++){
   const b=extend(base,d[i][reps[k]]);if(!b)continue;
   if(reps.some((r,j)=>reduce(a[r],b).every(x=>x===0)||reps.slice(0,j).some(s=>reduce(d[r][s],b).every(x=>x===0))))continue;
   dig(i+1,b,reps,[...w,k]);
  }
 }
 dig(0,[],[],[]);return {visited,out};
}
function physical(item){
 if(item.b.length!==5)throw Error('nonisolated candidate');
 const D=item.b.reduce((d,row,i)=>d*BigInt(row[i]),1n);
 const [t,c,X,Y,H]=item.b.map((r,i)=>-BigInt(r[5])*D/BigInt(r[i]));
 if(t<=0n||H<=0n||t*D<c*c||H*D<X*X||H*t<Y*Y)return false;
 if(H*(t*D-c*c)-t*X*X-Y*Y*D+2n*c*X*Y!==0n)return false;
 if(t*D===c*c&&H*D===X*X)return false;
 return rows().every(z=>z.reduce((v,n,j)=>v+BigInt(n)*[t,c,X,Y,H,D][j],0n)>0n);
}
function summary(){
 const e=enumerate(),physicalItems=e.out.filter(physical);
 return {visited:e.visited,lowAffine:e.out.length,threeAffine:e.out.filter(z=>z.n===3).length,
 fourAffine:e.out.filter(z=>z.n===4).length,physical:physicalItems.map(z=>({word:z.w,colors:z.n,coordinates:z.b.map((r,i)=>[-r[5],r[i]])}))};
}
module.exports={enumerate,physical,summary};
if(require.main===module)console.log(JSON.stringify(summary(),null,2));
