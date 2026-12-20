'use strict';

function tickFront(old) {
  return old.map((x,i)=>x^((old[i-1]||0)|(old[i-2]||0)));
}
function tickProfile(a,b) {
  const u=a.slice(),v=b.slice();
  for(let i=1;i<a.length;i++){
    u[i]=a[i]^(a[i-1]|b[i-1]);
    v[i]=b[i]^(u[i]|b[i-1]);
  }
  return [u,v];
}
function runChecks() {
  const rows=[Array.from({length:80},(_,i)=>Number(i===0))];
  for(let t=0;t<1070;t++)rows.push(tickFront(rows[t]));
  function profile(s) {
    const a=[0],b=[1];
    for(let i=1;i<27;i++){
      a.push(rows[s+i-1][2*i-1]);
      b.push(rows[s+i-1][2*i]);
    }
    return [a,b];
  }
  let chart=0;
  for(let s=1;s<1024;s++){
    const earlier=profile(s-1),now=profile(s);
    const [a,b]=tickProfile(...now);
    for(let i=0;i<a.length;i++){
      if(a[i]!==earlier[0][i]||b[i]!==earlier[1][i])throw Error('chart');
      chart++;
    }
  }
  let words=0;
  for(let d=1;d<=80;d++){
    for(let boundary=0;boundary<4;boundary++){
      const x=3, w=x+d+3;
      let a=Array(w).fill(0), b=Array(w).fill(0);
      for(let i=0;i<w;i++)b[i]=((i*5+boundary)>>1)&1;
      b[x]=1;
      for(let i=1;i<d;i++)b[x+i]=0;
      for(let h=0;h<d;h++)[a,b]=tickProfile(a,b);
      if(a[x+d]!==1)throw Error('forbidden word');
      words++;
    }
  }
  const even=[];
  for(let r=0;r<10;r++){
    const e=rows[2**r].findIndex((v,i)=>v!==rows[0][i]);
    if(e<=0)throw Error('missing physical record');
    if(e%2===0)even.push({r,e,i:e/2});
  }
  const hist=Array(2**even.length).fill(0);
  for(let s=0;s<1024;s++){
    let v=0;
    for(const z of even)v=2*v+rows[s+z.i-1][z.e];
    hist[v]++;
  }
  if(!hist.every(n=>n===1024/hist.length))throw Error('joint record law');
  return {paired_chart_site_comparisons:chart,forbidden_word_tests:words,
    physical_even_records_below_rank_ten:even,
    phase_histogram_bins:hist.length,occurrences_per_bin:hist[0]};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(runChecks(),null,2));
