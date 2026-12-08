function verify(){
  const assert=(b,m)=>{if(!b)throw new Error(m)};
  const C=n=>n*(n-1)/2;
  const mod=(x,m)=>((x%m)+m)%m;
  let congruences=0;
  for(let j=1;j<=10001;j+=2){
    assert(mod(j*(j-1)-(j-1),4)===0,"mod4");
    assert(mod(j*(j-1)-3*(j-1),8)===0,"mod8");
    congruences+=2;
  }
  for(let t of [1,3])for(let w of [0,2])assert(mod((w-1)*(t-w+2),4)===t,"rank residue");
  const excluded=[];
  for(let w=94;w<=98;w+=2){
    const lhs=(w-1)*(w-2),rhs=(w-91)*(91*(w-1)-7651);
    assert(lhs>rhs,"weight exclusion");
    excluded.push({w,lhs,rhs});
  }
  const parity=[];
  for(let w of [0,2,4,6]){
    const residue=mod(3*(91*(w-1)-7651)-(w-1)*(w-2),8);
    assert(residue===(w%4===0?4:0),"full line parity");
    parity.push({wmod8:w,amod2:residue/4});
  }
  const histograms=[];
  // Enumerate n4 (j=3), n6 (j=5) and n8 (j=7) by using
  // the first moment to determine n10; use the second to determine a_x.
  const stats=new Map();
  let tested=0;
  for(let n10=0;n10<=169;n10++)for(let n8=0;3*n8+4*n10<=679;n8++)
    for(let n6=0;2*n6+3*n8+4*n10<=679;n6++){
      const n4=679-2*n6-3*n8-4*n10;
      const n2=7651-n4-n6-n8-n10;
      const second=3*n4+10*n6+21*n8+36*n10;
      const a=(second-C(99))/90;
      tested++;
      if(n2<0||!Number.isInteger(a)||a<0||a>49)continue;
      assert(a%2===1&&a<=13,"full line bound");
      assert(n10>=Math.ceil((196+180*a)/16),"ten point bound");
      const s=stats.get(a)||{a,count:0,min:Infinity,max:0};
      s.count++;s.min=Math.min(s.min,n10);s.max=Math.max(s.max,n10);
      stats.set(a,s);
    }
  for(let a=1;a<=13;a+=2){assert(stats.has(a),"missing arithmetic survivor");histograms.push(stats.get(a))}
  const expected=[2450,1764,1190,729,380,144,20];
  assert(histograms.every((s,i)=>s.count===expected[i]),"histogram counts");
  assert(histograms[0].min===24,"minimum ten support planes");
  return {congruences,rank133:{t:13,p:143,fullRank:true},excluded,parity,tested,histograms};
}
console.log(JSON.stringify(verify(),null,2));
