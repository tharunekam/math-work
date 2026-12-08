// Exhaustively test unrestricted class counts against the single-split algorithm.
// Each off-diagonal bit describes a complete or empty join, each diagonal a class.
function checkSingleSplit() {
  const c2 = x => x * (x-1) / 2;
  const tally = {templates:0, profiles:0, whole:0, strict:0, sharp:0, stars:0, second:0, sharpFamily:0};
  const fail = (msg,extra) => { throw Error(msg+' '+JSON.stringify(extra)); };
  function check(n,bits,family=false) {
    const t=n.length, T=Array.from({length:t},()=>Array(t).fill(0));
    let pos=0, edges=0;
    for(let i=0;i<t;i++) for(let j=i;j<t;j++,pos++) {
      T[i][j]=T[j][i]=(bits>>pos)&1;
      edges+=T[i][j]*(i===j?c2(n[i]):n[i]*n[j]);
    }
    const x=n.map(()=>0);
    // This evaluator counts actual false positives and false negatives separately.
    function cost() {
      let errors=0;
      for(let i=0;i<t;i++) for(let j=i;j<t;j++) {
        const selected=i===j?c2(x[i]):x[i]*x[j];
        const pairs=i===j?c2(n[i]):n[i]*n[j];
        errors+=T[i][j]?pairs-selected:selected;
      }
      return errors;
    }
    let D=Infinity,least=Infinity,splits=Infinity,opt=null;
    function visit(i,total,split) {
      if(i===t) {
        const d=cost(); tally.profiles++;
        if(d<D || (d===D && (total<least || (total===least && split<splits)))) {
          D=d;least=total;splits=split;opt=x.slice();
        }
        return;
      }
      for(let k=0;k<=n[i];k++) {
        x[i]=k; visit(i+1,total+k,split+Number(k>0&&k<n[i]));
      }
    }
    visit(0,0,0);
    let R=Infinity,S=Infinity;
    for(let mask=0;mask<(1<<t);mask++) {
      const w=n.map((v,i)=>mask&(1<<i)?v:0);
      let whole=edges;
      for(let i=0;i<t;i++) {
        whole+=(1-2*T[i][i])*c2(w[i]);
        for(let j=i+1;j<t;j++) whole+=(1-2*T[i][j])*w[i]*w[j];
      }
      R=Math.min(R,whole); S=Math.min(S,whole); tally.whole++;
      for(let i=0;i<t;i++) if(!w[i]&&!T[i][i]) {
        let s=0;
        for(let j=0;j<t;j++) if(j!==i) s+=(2*T[i][j]-1)*w[j];
        if(s>0&&s<n[i]) S=Math.min(S,whole+c2(s)-s*s);
      }
    }
    const snapshot=()=>({n,bits,D,R,S,least,splits,opt});
    if(splits>1||S!==D||R<D) fail('profile optimization mismatch',snapshot());
    if(R>D) {
      tally.strict++;
      const i=opt.findIndex((v,j)=>v>0&&v<n[j]), a=opt[i], y=n[i]-a;
      if(T[i][i]||splits!==1||D<c2(a)+a*y||R-D>Math.min(c2(a+1),c2(y))||(3*a+1)*R>(4*a+2)*D) fail('rounding bound',snapshot());
      const equal=(3*a+1)*R===(4*a+2)*D;
      let selectedOutside=least-a, shape=n[i]===2*a+1 && selectedOutside===a;
      // Test graph shape directly, including all connections to unused classes.
      for(let p=0;p<t;p++) for(let q=p;q<t;q++) {
        if(p===q&&n[p]===1) continue;
        const required=p===i&&q===i?false:(p===i||opt[p]===n[p])&&(q===i||opt[q]===n[q]);
        if(Boolean(T[p][q])!==required) shape=false;
      }
      if(equal!==shape) fail('sharp equality classification',snapshot());
      if(equal) tally.sharp++;
      if(2*R===3*D) tally.stars++;
      else if(7*R>10*D) fail('second largest ratio',snapshot());
      if(7*R===10*D) {
        if(!equal||a!==2) fail('second equality classification',snapshot());
        tally.second++;
      }
    }
    if(family) {
      const a=n[0];
      if(D!==c2(a)+a*(a+1)||R!==a*(2*a+1)) fail('extremal family',snapshot());
      tally.sharpFamily++;
    }
    tally.templates++;
  }
  function partitions(t,remaining,lower,part) {
    if(part.length===t) {
      const pairs=t*(t+1)/2;
      for(let b=0;b<2**pairs;b++) check(part,b);
      return;
    }
    for(let v=lower;v*(t-part.length)<=remaining;v++) {
      part.push(v); partitions(t,remaining-v,v,part); part.pop();
    }
  }
  for(let t=1;t<=4;t++) partitions(t,t===4?10:18,1,[]);
  for(let a=1;a<=60;a++) check([a,2*a+1],3,true);
  return tally;
}
console.log(JSON.stringify(checkSingleSplit(),null,2));
