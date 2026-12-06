console.log(JSON.stringify((function audit() {
  let seed=0x5f463c1d;
  const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
  const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const mob=(a,n)=>{for(let i=0;i<n;i++)for(let j=0;j<a.length;j++)if(j&(1<<i))a[j]^=a[j^(1<<i)];return a};
  const stats={graphs:0,coefficientChecks:0,pointChecks:0,strictBudgetCases:0,extensionPoints:0,positiveSupportChecks:0,nonlinearGraphs:0,exhaustiveBilinear:0};
  function test(m,h,D,terms){
    let s=1<<h,nz=1<<(m-h),sz=s*s;
    const q=(x,y)=>{let a=0;for(const [i,j] of terms)a^=Number((x&i)===i&&(y&j)===j)^Number((x&j)===j&&(y&i)===i);return a};
    let P=Array.from({length:sz},()=>new Uint8Array(nz)),R=Array.from({length:sz},()=>new Uint8Array(nz)),B=0,zeros=0;
    for(let a=0;a<s;a++)for(let b=0;b<s;b++){check(q(a,b)===0,"old H");let w=pop(a)+pop(b);if(b&&w<=D-1)B+=D-w;if(a<b&&w<=D-2)B+=D-w}
    for(let z0=0;z0<nz;z0++){const z=z0<<h;let p=new Uint8Array(sz),r=new Uint8Array(sz),ok=true;
      for(let a=0;a<s;a++)for(let b=0;b<s;b++){const k=a+s*b; p[k]=q(a^z,b);r[k]=q(a^z,b^z)^p[k]^q(a,b^z);if(p[k]||r[k])ok=false;}
      let direct=true;for(let a=0;a<2*s;a++)for(let b=0;b<2*s;b++){const x=(a%s)^(a>=s?z:0),y=(b%s)^(b>=s?z:0);if(q(x,y))direct=false;}
      check(direct===ok,"extension equivalence");stats.pointChecks++;
      if(ok){zeros++;if(z0)stats.extensionPoints++}
      mob(p,2*h);mob(r,2*h);for(let k=0;k<sz;k++){P[k][z0]=p[k];R[k][z0]=r[k]}
    }
    let actual=0;
    for(let a=0;a<s;a++)for(let b=0;b<s;b++){
      let k=a+s*b,w=pop(a)+pop(b),p=P[k],r=R[k];
      check(!p[0]&&!r[0],"zero constant");
      for(let z=0;z<nz;z++)check(r[z]===R[b+s*a][z],"R symmetry");
      let ap=mob(p.slice(),m-h),ar=mob(r.slice(),m-h),dp=-1,dr=-1;
      for(let z=0;z<nz;z++){if(ap[z])dp=Math.max(dp,pop(z));if(ar[z])dr=Math.max(dr,pop(z))}
      check(dp<=D-w||dp===-1,"P degree");check(dr<=D-w||dr===-1,"R degree");
      if(!b||w>D-1)check(dp===-1,"P support");
      if(a===b||w>D-2)check(dr===-1,"R support");
      if(b)actual+=Math.max(dp,0);if(a<b)actual+=Math.max(dr,0);
      stats.coefficientChecks+=2;
    }
    check(actual<=B,"budget");
    if(B<m-h){check(zeros>=2&&zeros%2===0,"nominal parity");stats.strictBudgetCases++}
    if(actual<=m-h){check(zeros>=2**(m-h-actual),"support lower bound");stats.positiveSupportChecks++}
    stats.graphs++;if(D>2)stats.nonlinearGraphs++;
  }
  for(let m=2;m<=4;m++){let ps=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(i>=1||j>=1)ps.push([1<<i,1<<j]);for(let mask=0;mask<(1<<ps.length);mask++){test(m,1,2,ps.filter((_,i)=>mask&(1<<i)));stats.exhaustiveBilinear++}}
  for(let m=4;m<=9;m++)for(let h=1;h<=Math.min(3,m-1);h++)for(let D=2;D<=5;D++)for(let t=0;t<4;t++){
    const H=(1<<h)-1,terms=[];
    for(let i=0;i<15;i++){let a=1+rand((1<<m)-1),b=1+rand((1<<m)-1);if(a!==b&&pop(a)+pop(b)<=D&&((a|b)&~H))terms.push([a,b]);}
    // Seed with genuinely allowed monomials, avoiding near-empty random high-dimensional samples.
    for(let i=0;i<20;i++){let a=1<<rand(m),b=1<<rand(m),w=2+rand(D-1);for(let j=2;j<w;j++){if(rand(2))a|=1<<rand(m);else b|=1<<rand(m)}if(a!==b&&((a|b)&~H))terms.push([a,b]);}
    test(m,h,D,terms)
  }
  for(let D=3;D<=5;D++){let m=3*D-2;for(let t=0;t<5;t++){let terms=[];for(let i=0;i<20;i++){let a=1<<rand(m),b=1<<rand(m);for(let j=2;j<D;j++){if(rand(2))a|=1<<rand(m);else b|=1<<rand(m)}if(a!==b&&((a|b)&~1))terms.push([a,b]);}test(m,1,D,terms)}}
  return stats;
})()));
