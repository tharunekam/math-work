'use strict';
// Coordinates in rows[n] start at physical -n. Poly[d] starts at exponent 0.
function audit(maxK=8) {
 const caps=[1,4], table=[];
 for(let i=2;i<=maxK;i++)caps.push(2*caps[i-1]+4*caps[i-2]);
 const bit=(a,j)=>j>=0 && ((a>>BigInt(j))&1n)===1n;
 function check(test,msg){if(!test)throw Error(msg)}
 for(let k=1;k<=maxK;k++){
  const N=2**k,rows=[1n],poly=[1n]; let selected=0,interiorAt0=0,edgeTimes=[];
  for(let s=0;s<2*N;s++){const v=rows[s];rows.push((v<<2n)^((v<<1n)|v))}
  for(let d=1;d<N;d++){const v=poly[d-1];poly.push(v^(v<<1n)^(v<<2n))}
  for(let t=0;t<N;t++){let le=0,ri=0,inside=0;
   for(let d=0;d<N;d++){
    const u=t+N-1-d,p=poly[d],r=rows[u];
    if(u>0){
     le ^= +(bit(p,d-u)&&bit(r,0)&&bit(r,1));
     ri ^= +(bit(p,d+u-1)&&bit(r,2*u-1)&&bit(r,2*u));
     if(t===0 && bit(p,d+u-1))edgeTimes.push(u);
    }
    const lo=Math.max(-d,1-u),hi=Math.min(d,u-2);
    for(let j=lo;j<=hi;j++)if(bit(p,d+j)){
     inside^=+(bit(r,u+j)&&bit(r,u+j+1)); if(t===0)interiorAt0++;
    }
    if(t===0)for(let j=Math.max(-d,-u);j<=Math.min(d,u-1);j++)selected+=+bit(p,d+j);
   }
   check(le===+(t!==0)&&ri===1,'edge phase');
   check(+bit(rows[N+t],N+t)===(+bit(rows[t],t)^+(t===0)^inside),'physical center');
  }
  check(selected===caps.slice(0,k).reduce((x,y)=>x+y,0),'geometric source count');
  check(selected-interiorAt0===k,'interior count');
  check(edgeTimes.every((u,i)=>u===2**(k-1-i))&&edgeTimes.length===k,'edge times');
  table.push({k,N,gate_inputs_at_t0:selected,strict_interior_at_t0:interiorAt0,right_times:edgeTimes});
 }
 return table;
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(audit(Number(process.argv[2]||8)),null,2));
