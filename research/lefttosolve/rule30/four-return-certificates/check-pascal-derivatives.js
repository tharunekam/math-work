'use strict';
function verify(){
  let tested=0,terms=0,degree=0;
  const reports=[];
  for(let k=0;k<=9;k++){
    const j=2*k+3,w=j+1,mask=2**w-1;
    const sites=[j-2*k,...Array.from({length:k},(_,q)=>j-2*k+1+2*q)];
    let count=0;
    for(let s=0;s<32;s++){
      const seed=(Math.imul(s+101,64171)^Math.imul(s*s+519,131071))&mask;
      const rows=Int32Array.from({length:2**sites.length},(_,m)=>{
        let b=seed;
        sites.forEach((q,i)=>{if(m&(1<<i))b^=1<<q;});
        return b;
      });
      for(let t=0;t<=127;t++){
        const v=rows.reduce((sum,b)=>sum^(b>>>j&1),0);
        if(v!==Number((t&k)===k))throw Error('Pascal mismatch '+[k,s,t]);
        count++;tested++;terms+=rows.length;
        for(let i=0;i<rows.length;i++)rows[i]=(rows[i]^((rows[i]<<1)|(rows[i]<<2)))&mask;
      }
    }
    const free=2**(j%2)*(2*4**Math.floor(j/2)+1)/3;
    let observed=0;
    for(let subset=0;subset<2**j;subset++){
      let ok=true;
      for(let h=1;h<=Math.floor(j/2);h++){
        let required=1<<(j-2*h);
        for(let a=j-2*h+1;a<j;a+=2)required|=1<<a;
        if((subset&required)===required){ok=false;break;}
      }
      if(ok)observed++;
    }
    if(observed!==free)throw Error('free coefficient count '+j);
    degree+=observed;
    reports.push({order:k,site:j,assignments:2**sites.length,pascal_checks:count,free_coefficients:observed});
  }
  return{orders:reports.length,pascal_checks:tested,individual_outputs_summed:terms,free_monomial_total_across_tested_sites:degree,reports};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verify(),null,2));
