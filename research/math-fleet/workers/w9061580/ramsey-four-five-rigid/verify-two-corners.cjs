'use strict';
const {vertices,physical}=require('./verify-minimum-deficit.cjs');
const {cornerDomain}=require('./verify-marked-corner.cjs');

function checkTwoCorners(P,F,rd,cd,out,index) {
  let rows=rd,columns=cd;
  const gates=[];
  for(let h=0;h<2;h++) {
    const corner={u:F.u,z:F.Z[h],S:F.S,W:F.W,rowW:F.fixed,xz:h?F.xh:F.xz};
    const next=cornerDomain(P,corner,rows,columns,index);
    if(!next)return;
    rows=next.rows;columns=next.cols;
    if(next.gate)gates.push(next.gate);
  }
  const assignment=Array(10).fill(0);
  function visit(open,domains,patterns) {
    out.nodes++;
    if(!open) {
      out.physicalLeaves++;
      if(physical(assignment,P.A,P.B))out.solutions++;
      return;
    }
    const on=Array(10).fill(0),off=Array(10).fill(0);
    for(let b=0;b<13;b++) {
      let all=1023,any=0;
      for(const mask of domains[b]){all&=mask;any|=mask}
      for(const i of vertices(all&open))on[i]|=1<<b;
      for(const i of vertices(open&~any))off[i]|=1<<b;
    }
    let select=-1,choices;
    for(const i of vertices(open)) {
      const opts=rows[i].filter(m=>(m&on[i])===on[i]&&!(m&off[i]));
      if(!opts.length)return;
      if(!choices||opts.length<choices.length){select=i;choices=opts}
    }
    for(const m of choices) {
      const nextPatterns=patterns.slice();
      let valid=true;
      for(let g=0;g<gates.length;g++) {
        const gate=gates[g],i=gate.I.indexOf(select);
        if(i<0)continue;
        const wanted=gate.encode(m,gate.J);
        nextPatterns[g]=patterns[g].filter(p=>((p>>(i*gate.width))&gate.mask)===wanted);
        if(!nextPatterns[g].length){valid=false;break}
      }
      if(!valid)continue;
      const next=domains.map((opts,b)=>opts.filter(x=>(x>>select&1)===(m>>b&1)));
      if(next.some(xs=>!xs.length))continue;
      assignment[select]=m;
      visit(open^(1<<select),next,nextPatterns);
    }
  }
  visit(1023,columns,gates.map(g=>g.patterns));
}
module.exports={checkTwoCorners};