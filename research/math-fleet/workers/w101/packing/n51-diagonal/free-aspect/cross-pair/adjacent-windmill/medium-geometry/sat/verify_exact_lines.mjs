/** Independent two-axis truth table for the decision-diagram clauses.
 * A shared variable may control membership on either line, or the orientation
 * of several rectangles, so the two line sums cannot be satisfied independently.
 */
export function verifyExactLines(addExactLines,library) {
  let seed=0x61044a,yes=0,no=0,states=0;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
  for(let trial=0;trial<420;trial++){
    const count=2+rnd(6),nv=1+rnd(6),solver=new library.MinisatSolver();let S=2+rnd(22);
    const variable=()=>solver.new_var()+1,one=variable();solver.add_clause([one]);
    const lits=Array.from({length:nv},variable);
    const literal=()=>rnd(3)?(rnd(2)?1:-1)*lits[rnd(nv)]:(rnd(2)?one:-one);
    const rows=Array.from({length:count},()=>{
      const a=1+rnd(7),b=a+rnd(6);
      return {short:a,long:b,wide:literal(),xhit:literal(),yhit:literal()};
    });
    // Half of these examples have an independently planted common completion.
    if(trial%2===0){
      const assignment=rnd(2**nv);
      const on=l=>{const b=Math.abs(l)===one||Boolean(assignment&(1<<lits.indexOf(Math.abs(l))));return l>0?b:!b;};
      let x=0,y=0;
      for(const t of rows){const w=on(t.wide);if(on(t.xhit))x+=w?t.short:t.long;if(on(t.yhit))y+=w?t.long:t.short;}
      S=Math.max(x,y)+1+rnd(4);
      rows.push({short:S-x,long:S-x,wide:-one,xhit:one,yhit:-one},
                {short:S-y,long:S-y,wide:-one,xhit:-one,yhit:one});
    }
    function clause(...ls){
      if(ls.includes(one))return;const a=[...new Set(ls.filter(x=>x!==-one))];
      if(a.some(x=>a.includes(-x)))return;solver.add_clause(a);
    }
    const shapes=rows.map(p=>({...p,x:{start:()=>-one,end:()=>p.xhit},y:{start:()=>-one,end:()=>p.yhit}}));
    const r=addExactLines({S,shapes,variable,clause,one},[[0,0],[1,0]]);states+=r.states;
    let brute=false;
    for(let m=0;m<2**nv;m++){
      const on=l=>{const positive=Math.abs(l)===one||Boolean(m&(1<<lits.indexOf(Math.abs(l))));return l>0?positive:!positive;};
      let x=0,y=0;for(const p of rows){const w=on(p.wide);if(on(p.xhit))x+=w?p.short:p.long;if(on(p.yhit))y+=w?p.long:p.short;}
      if(x===S&&y===S){brute=true;break;}
    }
    const actual=Boolean(solver.solve());solver.delete();
    if(actual!==brute)throw Error('joint line SAT and truth table differ');
    if(actual)yes++;else no++;
  }
  return {tests:yes+no,feasible:yes,infeasible:no,states};
}
