"use strict";
function forcedPrefixes(words, original, makeCutoffChecker, cap) {
  const B = BigInt(cap), small = [], tooSmall = new Uint8Array(Math.floor(Math.sqrt(cap))+1);
  for(let n=2;n<tooSmall.length;n++)if(!tooSmall[n]) {
    small.push(n);
    for(let j=n*n;j<tooSmall.length;j+=n)tooSmall[j]=1;
  }
  const flags=new Map();
  function prime(q) {
    if(q<2n || q>B)return false;
    const n=Number(q);
    if(flags.has(n))return flags.get(n);
    let yes=true;
    for(const p of small){if(p*p>n)break;if(n%p===0){yes=false;break}}
    flags.set(n,yes);return yes;
  }
  const K=st=>3n*st.X.reduce((a,p)=>a*p,1n);
  const certify=makeCutoffChecker({K},prime,cap,null);
  const encoded=new Map(), byBranch={};
  for(const {branch,example,fullWord} of words){
    const root=original.find(x=>x.root.b===branch).root;
    let st={level:41,b:BigInt(branch),c:0,D:1n<<BigInt(root.exponent),X:root.X.map(BigInt)};
    const steps=[];
    for(const candidate of fullWord.slice(5)) {
      const q=BigInt(candidate), key=[st.b,st.D,...st.X,q].join("/");
      let v=encoded.get(key);
      if(!v){
        const rows=[];
        function subsets(i,prod,ix) {
          if(i===st.X.length) {
            if(!ix.length)return;
            for(let k=1,p=prod*2n;p<=B+1n;k++,p*=2n) {
              if(p-1n>=q && prime(p-1n))rows.push({q:p-1n,indices:ix,j:0,k});
            }
            return;
          }
          subsets(i+1,prod,ix);
          if(prod*st.X[i]*2n<=B+1n)subsets(i+1,prod*st.X[i],[...ix,i]);
        }
        subsets(0,1n,[]);
        rows.sort((a,b)=>a.q<b.q?-1:a.q>b.q?1:0);
        const proof=q<=B?certify(st,q,rows):null;
        v={state:{level:st.level,floor:String(st.b),twiceK:String(2n*K(st)),scale:String(st.D),factors:st.X.map(String)},next:String(q),proof};
        encoded.set(key,v);
      }
      steps.push(key);
      if(!v.proof)break;
      let n=q+1n,k=0;
      while(n%2n===0n){n/=2n;k++;}
      const keep=[];
      for(const f of st.X){if(n%f===0n)n/=f;else keep.push(f)}
      if(n!==1n || q<=st.b || st.D>=2n*K(st))throw Error("Invalid arithmetic prefix");
      st={level:st.level-1,b:q,c:0,D:st.D<<BigInt(k),X:[...keep,q]};
    }
    (byBranch[branch]??=[]).push({example,steps});
  }
  return {cap,states:[...encoded.entries()].map(([k,v])=>({key:k,...v})),byBranch};
}

function independentlyCheck(report, verifyForcedTree) {
  const byKey=new Map(report.states.map(row=>[row.key,row]));
  if(byKey.size!==report.states.length)throw Error("Repeated threshold proposal");
  let edges=0, charges=0;
  for(const row of report.states) {
    if(!row.proof)continue;
    const a=row.state, q=row.proof;
    const start={level:a.level,b:BigInt(a.floor),c:0,D:BigInt(a.scale),X:a.factors.map(BigInt)};
    const checker=verifyForcedTree(report.cap,null,start);
    checker.consume([q.q,q.mersenne,q.charges.map(c=>c.q),[row.next]]);
    checker.consume(null);
    const result=checker.finish();
    if(result.states!==2 || result.edges!==1)throw Error("Lost a forced child");
    edges++;charges+=q.charges.length;
  }
  const depthCounts={};
  for(const [branch,words] of Object.entries(report.byBranch)) {
    const counts={};
    for(const {steps} of words){
      if(!steps.length)throw Error("Missing history");
      const tested=steps.map(k=>byKey.get(k));
      if(tested.some(r=>!r) || tested.slice(0,-1).some(r=>!r.proof) || tested.at(-1).proof)
        throw Error("Unexpected stopping index");
      const depth=steps.length-1;
      counts[depth]=(counts[depth]||0)+1;
    }
    depthCounts[branch]=counts;
  }
  return {independentlyVerifiedEdges:edges,charges,depthCounts};
}
if(require.main===module) {
  const {makeCutoffChecker}=require("../../../../../lower.cjs");
  const {verifyForcedTree}=require("../../../../../verify.cjs");
  const earlier=require("../nine-histories.json");
  const small=require("./histories.json").full;
  const words=small.concat(earlier.words.map((fullWord,example)=>({branch:383,example,fullWord})));
  const out=forcedPrefixes(words,require("../registered-four-children.json"),makeCutoffChecker,8000000);
  out.verification=independentlyCheck(out,verifyForcedTree);
  process.stdout.write(JSON.stringify(out,null,2)+"\n");
}
module.exports={forcedPrefixes,independentlyCheck};
