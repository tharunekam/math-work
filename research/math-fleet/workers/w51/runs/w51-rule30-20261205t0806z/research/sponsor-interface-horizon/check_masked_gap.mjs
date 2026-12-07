function audit(maxH) {
  const cases = [];
  for(let h=2;h<=maxH;h++) {
    const width = 2*h+1, centerBit = 1<<h, mask = (1<<width)-1;
    const params = [];
    for(let d=0;d<=h;d++) for(let p=1;p<=h;p++) for(let T=0;T<=h;T++)
      if(d+2*(T+p)===h) params.push({d,T,p,clocked:0,witnessed:0,rows:0});
    for(let row=0;row<=mask;row++) {
      if(!(row&centerBit)) continue;
      let state=row, trace=0,gate=0;
      for(let t=0;t<=h;t++) {
        if(state&centerBit) trace|=1<<t;
        if((state|(state>>>1))&centerBit)gate|=1<<t;
        state=((state<<1)^(state|(state>>>1)))&mask;
      }
      for(const e of params) {
        e.rows++;
        const centerMask=((1<<(h-e.p+1))-1)&~((1<<e.T)-1);
        const gateMask=((1<<(h-e.p))-1)&~((1<<e.T)-1);
        if((((trace>>>e.p)^trace)&centerMask)||(((gate>>>e.p)^gate)&gateMask))continue;
        e.clocked++;
        let found=false;
        for(let j=e.d+1;j<=h;j++)found ||= !!(row&(1<<(h-j)));
        if(!found)throw Error('Empty western interval at '+[h,row,e.d,e.T,e.p]);
        e.witnessed++;
      }
    }
    cases.push(...params);
  }
  const sharp={initial_center:true,initial_west:[false],t0_center:true,t1_center:true,p:1,T:0,d:0};
  return {max_horizon:maxH,comparison_configurations:cases.reduce((s,e)=>s+e.rows,0),matching_windows:cases.reduce((s,e)=>s+e.clocked,0),parameters:cases,shortened_bound_counterexample:sharp};
}
console.log(JSON.stringify(audit(9),null,2));
