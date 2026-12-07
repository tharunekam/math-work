function audit() {
  const pop = x => { let n=0; for (;x;x&=x-1) n++; return n; };
  let count=0, incidenceEqual=0, cauchyEqual=0, fourActive=0, twentyActive=0;
  function test(rows,N) {
    const s=rows.length, freq=Array(N).fill(0);
    let a=0, min=N, shared=0, exact=0;
    for(let i=0;i<s;i++){
      const z=rows[i], k=pop(z); min=Math.min(min,k);a+=k;
      for(let j=0;j<N;j++)freq[j]+=(z>>>j)&1;
      for(let j=0;j<i;j++){const h=pop(z&rows[j]);exact+=2*h;shared=Math.max(shared,h);}
    }
    const m=2*min, sq=freq.reduce((z,c)=>z+c*c,0);
    if(s*m>2*a||sq!==a+exact||a*a>N*sq||exact>s*(s-1)*shared)throw new Error("moment identity");
    if(s*m*m>N*(2*m+4*Math.max(0,s-1)*shared))throw new Error("undivided bound");
    if(s*m>4*N && m*m>8*N*shared)throw new Error("four-alternative");
    if(s*m>20*N && 9*m*m>40*N*shared)throw new Error("twenty-alternative");
    incidenceEqual+=Number(exact===s*(s-1)*shared);cauchyEqual+=Number(a*a===N*sq);
    fourActive+=Number(s*m>4*N);twentyActive+=Number(s*m>20*N);count++;
  }
  for(const [s,N] of [[2,4],[3,4],[4,4],[4,5],[5,4]]) {
    const mask=(1<<N)-1;
    for(let code=0;code<2**(s*N);code++){
      const rows=[];let rest=code;
      for(let i=0;i<s;i++){rows.push(rest&mask);rest>>>=N;}
      test(rows,N);
    }
  }
  let state=0x96ac00e1;
  const next=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state;};
  for(let k=0;k<30000;k++){
    const s=5+next()%51,N=3+next()%22,mask=(1<<N)-1;
    const mode=k%4,rows=[];
    for(let i=0;i<s;i++){
      let x=next()&mask;
      if(mode===0)x|=next()&mask;
      if(mode===1)x&=next()&mask;
      if(mode===2)x|=1;
      rows.push(x);
    }
    test(rows,N);
  }
  return {count,incidenceEqual,cauchyEqual,fourActive,twentyActive};
}
console.log(JSON.stringify(audit(),null,2));
