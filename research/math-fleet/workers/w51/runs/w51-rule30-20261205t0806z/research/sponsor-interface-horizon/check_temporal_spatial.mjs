function audit() {
  const assert=(v)=>{if(!v)throw Error("independent reconstruction mismatch")};
  let inputs=0,pairs=0,expanded=0;
  const worst=[];
  for(let width=1;width<=8;width++) {
    let max=0, example={};
    for(let onset=0;onset<width;onset++)for(let word=0;word<(1<<width);word++){
      const period=width-onset, mask=(1<<width)-1;
      let a=0,b=word;
      const seen=new Map(),history=[];
      for(let d=0;;d++){
        const shifted=(b>>1)|(((b>>onset)&1)<<(width-1));
        const c=(shifted^(b|a))&mask;
        let code=0;
        for(let t=width-1;t>=0;t--)code=3*code+((b>>t)&1?2:(c>>t)&1);
        assert(code<3**width);
        if(seen.has(code)){
          const i=seen.get(code);assert(history[i][0]===b&&history[i][1]===c);
          assert(d<=3**width);
          const length=d-i;
          if(d>max){max=d;example={onset,period,word,preperiod_depth:i+1,spatial_period:length}}
          break;
        }
        seen.set(code,d);history.push([b,c]);pairs++;
        // An ordinary non-cyclic time strip independently checks the first
        // six depth transitions before and after the clock's temporal onset.
        if(d<=5){
          const sample=(time)=> time<onset?time:onset+((time-onset)%period);
          const scalar=(k,t)=> k===0?0:k===1?(word>>sample(t))&1:
            scalar(k-1,t+1)^(scalar(k-1,t)|scalar(k-2,t));
          for(let t=0;t<width+period;t++){
            assert(((b>>sample(t))&1)===scalar(d+1,t));expanded++;
          }
        }
        a=b;b=c;
      }
      inputs++;
    }
    worst.push({window:width,largest_distinct_pair_count:max,example});
  }
  return {all_initial_temporal_words:inputs,distinct_three_digit_states:pairs,independent_scalar_checks:expanded,worst};
}
console.log(JSON.stringify(audit(),null,2));
