'use strict';

function triplesStayDistinct(row) {
  const sums = new Set();
  for (let i=0;i<row.length;i++) for (let j=i;j<row.length;j++) for (let k=j;k<row.length;k++) {
    const c=row[i]+row[j]+row[k];
    if (sums.has(c)) return false;
    sums.add(c);
  }
  return true;
}

function verify(n=40) {
  let rows=0, crossTests=0, startTests=0, equalities=0;
  function check(a) {
    rows++;
    const size=a.length, count=[], most=[];
    for (let h=0;h<=n;h++) {
      const forward=a.map((_,i)=>a.slice(i+1).filter(b=>b-a[i]<=h).length);
      const m=Math.max(0,...forward), g=forward.reduce((x,y)=>x+y,0);
      count.push(g);most.push(m);
      const sq=forward.reduce((u,v)=>u+v*v,0);
      if (sq+m>3*h) throw Error('squared endpoint ledger mismatch');
      for(let s=1;s<size;s++) {
        const bad=forward.filter(f=>f>=s).length;
        if (bad && s*s*bad+s>3*h) throw Error('fixed size mismatch');
        startTests++;
      }
    }
    for(let l=0;l<=n;l++)for(let h=0;h<=n;h++) {
      const lhs=most[l]*(1+count[h]),rhs=l+2*h;
      if(lhs>rhs)throw Error('cross-scale packing mismatch');
      if(lhs===rhs&&lhs>0)equalities++;
      crossTests++;
    }
  }
  function visit(a,start) {
    check(a);
    for(let v=start;v<=n;v++){
      a.push(v);
      if(triplesStayDistinct(a))visit(a,v+1);
      a.pop();
    }
  }
  visit([0],1);
  return {command:'node verify_global_short_spans.js',diameter:n,anchoredRows:rows,
    crossWidthComparisons:crossTests,fixedRankWindowComparisons:startTests,positiveProductEqualities:equalities};
}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
