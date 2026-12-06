// Exhaust all three-valued 3-by-3 profiles and both square sidelengths.
// Run with node verify_mixed_drift_grid.mjs.
let profiles=0;
let checks=0;
for(let encoded=0; encoded<3**9; encoded++){
  const cells=[];
  let remaining=encoded;
  for(let k=0;k<9;k++){cells.push(remaining%3); remaining=Math.floor(remaining/3);}
  const get=(i,j)=>cells[3*i+j];
  for(const sx of [-1,1]) for(const sy of [-1,1]) for(const n of [1,2]){
    let energy=0, signed=0, maximum=0;
    for(let i=0;i<n;i++) for(let j=0;j<n;j++){
      const horizontal=get(i+1,j)-get(i,j);
      const vertical=get(i,j+1)-get(i,j);
      energy+=Math.abs(horizontal)+Math.abs(vertical);
      signed+=sx*horizontal+sy*vertical;
      maximum=Math.max(maximum,sx*horizontal,sy*vertical);
    }
    let boundary=0;
    for(let k=0;k<n;k++){
      boundary+=sx*(get(n,k)-get(0,k))+sy*(get(k,n)-get(k,0));
    }
    if(signed!==boundary || Math.abs(boundary)>4*n || energy>4*n*n*maximum+4*n){
      throw new Error(JSON.stringify({encoded,n,sx,sy,energy,signed,boundary,maximum}));
    }
    checks++;
  }
  profiles++;
}
console.log(JSON.stringify({profiles,checks}));
