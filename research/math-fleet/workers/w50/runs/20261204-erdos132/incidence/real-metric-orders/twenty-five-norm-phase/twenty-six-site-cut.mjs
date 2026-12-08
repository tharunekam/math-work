// One-sided cut capacities for a 26-site digit illuminated from nine outside pins on seven ordinary radii.
const m=26,q=7,panels=[];
function gen(dis,left,lo){
 if(dis.length===q){if(left===0){const e=dis.reduce((n,x)=>n+x*(x-1)/2,0)-36;
  if(e<=1){const caps=Array(m+1).fill(-Infinity);caps[0]=0;
   for(const f of dis){const before=[...caps];
    for(let k=0;k<=m;k++)for(let j=0;j<=f&&j<=k;j++)caps[k]=Math.max(caps[k],before[k-j]+j*(f-j));
   }panels.push({blocks:dis,excess:e,caps});
  }}return;}
 for(let x=lo;x*(q-dis.length)<=left;x++)gen([...dis,x],left-x,x);
}
gen([],m,0);
const cut=[];
for(let k=1;k<=m/2;k++){
 const basic=Math.max(...panels.filter(p=>!p.excess).map(p=>p.caps[k]));
 const one=Math.max(...panels.filter(p=>p.excess===1).map(p=>p.caps[k]));
 const r={smallerSide:k,sixPinCap:6*basic+Math.max(1,one-basic),cutSize:k*(m-k)};
 if(k>=7&&r.sixPinCap>=r.cutSize)throw Error("uncertified six-pin cut");
 cut.push(r);
}
console.log(JSON.stringify({panels:panels.map(({blocks,excess})=>({blocks,excess})),cut},null,2));
