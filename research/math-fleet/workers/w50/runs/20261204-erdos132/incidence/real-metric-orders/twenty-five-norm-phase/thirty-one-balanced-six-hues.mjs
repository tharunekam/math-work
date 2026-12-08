import {catalogue,I} from "./matched-small-fixed-spectra.mjs";

const shapes=[[10,12,12],[11,11,12],[11,12,12],[12,12,12]];
for(const palette of [[1,3,4,7,9,12],[1,3,4,7,9,13]]){
 const rows=catalogue(palette.map(I),null,null,null,12);
 for(const shape of shapes){
  const L=shape.reduce((a,b)=>a+b,1),E=shape.reduce((a,m)=>a+m*(m-1)/2,0),cap=E-5*L;
  const bounds=shape.map(m=>rows[m].filter(row=>row[5]<=cap));
  let tuples=0,surviving=0;
  for(const a of bounds[0])for(const b of bounds[1])for(const c of bounds[2]){
   if(a[5]+b[5]+c[5]>cap)continue;
   if(![a,b,c].some((r,i)=>shape[i]===12&&r.slice(0,6).every(v=>v>0)))continue;
   tuples++;if([0,1,2,3,4].every(i=>a[i]+b[i]+c[i]>=L))surviving++;
  }
  if(surviving)throw Error("unresolved physical palette tuple");
  console.log(JSON.stringify({palette,shape,diameterCap:cap,tuples,surviving}));
 }
}
