function runClockAudit() {
  const out={periodic_drivers:0,finite_initial_states:0,observed_black_windows:0,exact_matching_runs:0,
    early_black_failures:0,final_white_failures:0,physical_updates:0,largest_valuation:0};
  const bit=(z,p,t)=>(z>>>(t%p))&1;
  const order=n=>{let x=3n*n+2n,d=0;while(!(x&1n)){x>>=1n;d++;}return d;};
  for(let p=2;p<=8;p++)for(let z=1;z<2**p-1;z++){
    out.periodic_drivers++;
    for(let seed=0;seed<40;seed++){
      out.finite_initial_states++;
      const times=3*p+4,rows=[BigInt(seed)];
      for(let t=0;t<times;t++){
        const x=rows[t],w=bit(z,p,t);
        rows.push((x>>1n)^(x|((x<<1n)+BigInt(w))));out.physical_updates++;
      }
      for(let A=0;A<2*p;A++) {
        if(!bit(z,p,A))continue;
        let k=0;while(bit(z,p,A+k+1))k++;
        const d=order(rows[A]);
        let actual=null;
        for(let j=0;j<=k;j++)if(Number(rows[A+j]&1n)===bit(z,p,A+j+1)){actual=j;break;}
        const expected=d===k?null:Math.min(d,k);
        if(actual!==expected)throw Error("block law");
        out.observed_black_windows++;
        if(d===k)out.exact_matching_runs++;
        else if(d<k)out.early_black_failures++;
        else out.final_white_failures++;
        out.largest_valuation=Math.max(out.largest_valuation,d);
      }
    }
  }
  return out;
}

console.log(JSON.stringify(runClockAudit(),null,2));
