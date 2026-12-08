function capacity(step) {
  const mod=BigInt(step);
  let best=null, witness=null;
  const consider=(delta,square,i,j)=>{
    if(delta>0n&&(best===null||delta<best)) {best=delta;witness={square,i,j};}
  };
  for(const square of [false,true]) {
    let a=0n,b=1n,previous=null;const last=new Map();
    for(let j=0;;j++) {
      const x=square?a*a:a;
      if ((square?j>=2:true) && (previous===null||x>previous)) {
        if(previous!==null&&j>=4&&best!==null&&x-previous>=best)break;
        const residue=x%mod,old=last.get(residue);
        if(old)consider(x-old.x,square,old.i,j);
        last.set(residue,{x,i:j});previous=x;
      }
      [a,b]=[b,a+b];
    }
  }
  return {step,maximum_length:String(best/mod),first_axis_gap:String(best),witness};
}
function searchSteps(maxLength, maxStep) {
  const limit=(maxLength-1)*maxStep, f=[0n,1n], bound=BigInt(limit);
  while (f.at(-1)<=3n*bound) f.push(f.at(-1)+f.at(-2));
  const gaps=new Map();
  for(const square of [false,true]) {
    const start=square?2:0;
    const values=f.map(u=>square?u*u:u);
    for(let j=start;j<f.length;j++)for(let i=start;i<j;i++) {
      const v=values[j]-values[i];
      if(v>0n&&v<=bound&&!gaps.has(Number(v)))gaps.set(Number(v),{square,i,j});
    }
  }
  const least=new Map(), losses=[];
  for(let d=1;d<=maxStep&&least.size<maxLength-1;d++) {
    let h=1;
    while(h<maxLength&&!gaps.has(h*d))h++;
    for(let k=2;k<=h;k++)if(!least.has(k))least.set(k,d);
    losses.push(h===maxLength?null:{multiple:h,...gaps.get(h*d)});
  }
  if(least.size!==maxLength-1)throw Error("exhausted");
  const changes=[...least].filter(([k,d])=>least.get(k-1)!==d).map(([first_length,step])=>({first_length,step}));
  return {max_length:maxLength,least_step:least.get(maxLength),changes,earlier_step_witnesses:losses.slice(0,-1)};
}
if(require.main===module){const rows=Array.from({length:1024},(_,i)=>capacity(i+1));let current=0n;const records=rows.filter(r=>{const n=BigInt(r.maximum_length);if(n<=current)return false;current=n;return true});const brute=searchSteps(1024,4000);for(const r of rows.slice(0,brute.least_step-1)){const w=brute.earlier_step_witnesses[r.step-1];if(w.multiple!==Number(r.maximum_length))throw Error("independent scan mismatch")}if(BigInt(rows[brute.least_step-1].maximum_length)<1024n)throw Error("least failed");console.log(JSON.stringify({rows,records,brute},null,2));}
module.exports={capacity,searchSteps};
