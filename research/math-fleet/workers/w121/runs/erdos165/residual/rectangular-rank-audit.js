// Run with node. Independent exact augmented-graph recurrence vs row selection.
function audit() {
  function graphRank(p,q,rows) {
    const n=2*p+q, adj=Array(n).fill(0);
    function edge(i,j) {adj[i]|=1<<j;adj[j]|=1<<i;}
    for(let i=0;i<p;i++) {
      for(let j=0;j<q;j++) edge(2*i+((rows[i]>>j)&1),2*p+j);
      for(let k=0;k<p;k++) if((rows[k]&~rows[i])===0) edge(2*i,2*k+1);
    }
    const memo=new Map([[0,0]]);
    function rec(M) {
      if(memo.has(M)) return memo.get(M);
      const b=M&-M,v=31-Math.clz32(b),R=M^b;
      const ans=Math.max(rec(R),1+rec(R&~adj[v]));memo.set(M,ans);return ans;
    }
    return rec((1<<n)-1);
  }
  function pop(m) {let c=0;while(m){m&=m-1;c++;}return c}
  function rowRank(p,q,rows) {
    let a=p;
    for(let U=1;U<(1<<q);U++){
      const l=rows.map(r=>(r&U)===0?1:((r&U)===U?0:-1));
      for(let S=0;S<(1<<p);S++){
        let ok=true;
        for(let i=0;i<p&&ok;i++) if(S&(1<<i)){
          if(l[i]===-1){ok=false;break}
          for(let k=0;k<p;k++)if((S&(1<<k))&&l[i]===1&&l[k]===0&&(rows[i]&~rows[k])===0){ok=false;break}
        }
        if(ok)a=Math.max(a,pop(S)+pop(U));
      }
    }
    return a;
  }
  function expect(p,q){return Math.max(p,q)+(p===q&&p>=1&&p<=3?1:0)}
  function template(p,q){
    if(p===0||q===0)return Array(p).fill(0);
    if(p<q||(p===q&&p<=3))return Array.from({length:p},(_,i)=>1<<i);
    if(p>q)return Array.from({length:p},(_,i)=>i===0?0:i===1?(1<<q)-1:i<=q?1<<(i-2):0);
    return Array.from({length:p},(_,i)=>i<p-2?1<<i:i===p-2?1|(1<<(p-2)):((1<<q)-1)^(1<<(p-2)));
  }
  let matrices=0,rankChecks=0,rectangles=[],templateChecks=0;
  for(let p=0;p<=5;p++)for(let q=0;q<=5;q++)if(p*q<=12){
    let min=Infinity,hist={};
    for(let code=0;code<2**(p*q);code++){
      const rows=Array.from({length:p},(_,i)=>(code>>(i*q))&((1<<q)-1));
      const a=graphRank(p,q,rows),b=rowRank(p,q,rows);
      if(a!==b)throw Error(`rank mismatch ${p},${q},${code}: ${a},${b}`);
      matrices++;rankChecks++;min=Math.min(a,min);hist[a]=(hist[a]||0)+1;
    }
    if(min!==expect(p,q))throw Error(`minimum mismatch ${p},${q}`);
    rectangles.push({p,q,min,hist});
  }
  for(let p=0;p<=8;p++)for(let q=0;q<=8;q++){
    const rows=template(p,q),a=graphRank(p,q,rows),b=rowRank(p,q,rows);
    if(a!==expect(p,q)||b!==a)throw Error(`template mismatch ${p},${q}: ${a},${b}`);
    templateChecks++;
  }
  return {scope:"All signings for 0<=p,q<=5, pq<=12; exact augmented adjacency deletion recurrence independently compared with row-set enumeration. Explicit templates for 0<=p,q<=8. Finite corroboration only.",matrices,rankChecks,templateChecks,rectangles,passed:true};
}
console.log(JSON.stringify(audit(),null,2));
