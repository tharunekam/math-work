// Exact finite-field regression for the sharp selected-cycle size bound.
// This checks specializations, not the universal argument or Lean kernel.
function verify() {
  let cases=0, faces=0, edgeRows=0, scalarChecks=0, nonzeroChecks=0;
  const mod=(x,p)=>(x%p+p)%p;
  for (const p of [17,101]) {
    let bin=[1];
    for(let d=1;d<p;d++) {
      bin=[1,...bin.slice(1).map((x,j)=>mod(x+bin[j],p)),1];
      if(bin.length!==d+1) throw Error("Pascal length");
      const w=bin.map((x,i)=>mod(i%2?-x:x,p));
      const sections=w.map((_,i)=>{let v=1;return Array.from({length:d},()=>{const a=v;v=mod(v*i,p);return a;});});
      for(const c of w){if(c===0)throw Error("zero dependence coefficient");nonzeroChecks++;}
      const rows=new Map();
      const add=(u,v,sign,c,s)=>{const key=u+","+v;if(!rows.has(key))rows.set(key,Array(d).fill(0));const a=rows.get(key);for(let j=0;j<d;j++)a[j]=mod(a[j]+sign*c*s[j],p);};
      // A=0..d, B=d+1,d+2, C=d+3,d+4. All A before B before C.
      for(let i=0;i<=d;i++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
        const u=d+1+b,v=d+3+c;
        const a=mod((b+c)%2?-w[i]:w[i],p);
        if(!a)throw Error("zero face");
        add(i,u,1,a,sections[i]);add(i,v,-1,a,sections[i]);add(u,v,1,a,sections[i]);faces++;
      }
      if(rows.size!==4*(d+1)+4)throw Error("edge count");
      for(const row of rows.values()){edgeRows++;for(const x of row){scalarChecks++;if(x!==0)throw Error("nonzero boundary");}}
      cases++;
    }
  }
  return {cases,faces,edgeRows,scalarChecks,nonzeroChecks,failedAssertions:0};
}
console.log(JSON.stringify(verify(),null,2));
