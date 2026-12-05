
export function conditionalAllPlaneMask(g,physical) {
 const {N,F,rep,add,sub}=g,mask=new Uint8Array(Math.ceil(N*N/8));let evaluations=0;
 function reject(d,t){const k=N*d+t;mask[k>>3]|=1<<(k&7);}
 for(let f=0;f<F;f++){const a=[],b=[];for(let x=0;x<N;x++){const v=physical[f*N+x];if(v===1)a.push(x);else if(v===2)b.push(x);}
  for(let j=1;j<a.length;j++)for(let i=0;i<j;i++){const x=a[i],y=a[j],d=rep[sub(x,y)],xy=add(x,y);for(const z of b){const t=add(xy,z);reject(d,t);reject(rep[sub(x,z)],t);reject(rep[sub(y,z)],t);evaluations++;}}
 }
 return {evaluations,mask};
}
export function filterConditionalNativeRows(rows,scope,physicalMask) {
 const result=[];for(const [s,n,encoded]of scope){const original=Uint8Array.fromBase64(encoded),kept=[],deaths=[];
  for(const m of rows[s]){const j=m.id-1;if(!(original[j>>3]&(1<<(j&7))))continue;const fail=m.cells.find(([d,t])=>{const k=d*2187+t;return physicalMask[k>>3]&(1<<(k&7));});if(fail)deaths.push([m.id,...fail]);else kept.push(m.id);}
  if(kept.length+deaths.length!==n)throw Error('lost row outside the signed spectrum');result.push([s,n,kept,deaths]);
 }return result;
}
