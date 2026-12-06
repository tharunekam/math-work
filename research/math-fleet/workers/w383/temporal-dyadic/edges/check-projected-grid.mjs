function audit() {
  const configs=[[16,1,1,2,1],[32,3,3,4,2],[32,4,4,8,2],[64,4,4,8,2]];
  const maximum=7*64, rows=[1n], kernels=[1n], cumulative=[0n], pairRows=[0n];
  for(let s=1;s<=maximum;s++) {
    const x=rows[s-1],g=kernels[s-1],y=(x<<2n)^((x<<1n)|x);
    rows.push(y); pairRows.push(y&(y>>1n)); kernels.push(g^(g<<1n)^(g<<2n));
    cumulative.push(cumulative[s-1]^g);
  }
  const bit=(v,n)=>n<0?0:Number((v>>BigInt(n))&1n);
  const parity=v=>{for(let w=1024;w;w>>=1)v^=v>>BigInt(w);return Number(v&1n);};
  const report=[];
  for(const [N,L,R,period,transient] of configs) {
    const lo=Math.max(transient,period+Math.max(L,R+1),L+R+1);
    const hi=N-2*period;
    let checks=0, pointChecks=0;
    for(let t=lo;t<=hi;t++) {
      const first=bit(rows[t],t);
      let ml,mr;
      const fields=new Map();
      for(let q=0;q<=6;q++) {
        const n=q*N+t;
        for(let z=-q-1;z<=q+1;z++) {
          const pos=z*N, actual=bit(rows[n],n+pos);
          let left=0,right=0,interior=0;
          for(let s=t;s<n;s++){
            const d=n-1-s;
            // Bit index s+j of each pair evaluates the spatial Green coefficient d+j-pos.
            const hits=pairRows[s]&(kernels[d]>>BigInt(d-s-pos));
            left^=parity(hits&((1n<<BigInt(L))-1n));
            right^=parity(hits>>BigInt(2*s-R));
            interior^=parity(hits&(((1n<<BigInt(2*s-R))-1n)^((1n<<BigInt(L))-1n)));
          }
          const homogeneous=first&bit(kernels[q],q+z);
          if(actual!==(homogeneous^left^right^interior))throw Error("physical field");
          fields.set(q+","+z,[left,right]);
          if(q===1&&z===0){ml=left;mr=right;}
          if(q>=2){
            if(left!==(ml&bit(cumulative[q],q+z-1)))throw Error("left macro Green");
            if(right!==(mr&bit(cumulative[q],q-z-1)))throw Error("right macro Green");
          }
          checks++;
        }
      }
      for(let q=0;q<6;q++)for(let z=-q-1;z<=q+1;z++){
        const get=(n,j,i)=>(fields.get(n+","+j)||[0,0])[i];
        const l=get(q+1,z,0)^get(q,z-1,0)^get(q,z,0)^get(q,z+1,0);
        const r=get(q+1,z,1)^get(q,z-1,1)^get(q,z,1)^get(q,z+1,1);
        if(l!==(ml&Number(z===-q))||r!==(mr&Number(z===q)))throw Error("macro point source");
        pointChecks++;
      }
    }
    report.push({N,L,R,period,transient,good_offsets:[lo,hi],physical_fields:checks,paired_point_source_checks:pointChecks});
  }
  return report;
}
console.log(JSON.stringify(audit(),null,2));
