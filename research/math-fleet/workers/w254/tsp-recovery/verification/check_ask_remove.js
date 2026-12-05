function replay(program) {
  const programPart=program.split("-- ask at 83")[1].split("-- final_vertex at 109")[0];
  const ops=Array.from(programPart.matchAll(/^\s*\.(\w+)\s+((?:\d+\s*)+),/gm),
    m=>[m[1],...m[2].trim().split(/\s+/).map(Number)]);
  if (ops.length!==26) throw Error("Unexpected source program boundary");
  let askInputs=0, removeInputs=0, instructions=0, overlap=0, empty=0, oversize=0;
  const branches=new Map();
  for (let m=0;m<=12;++m) for (let lower=0;lower<4;++lower) for (let selector=0;selector<4;++selector) {
    const base=32+lower, a=selector===3 ? m+7 : (selector+2*lower)%(m+1);
    const b=(selector+5*lower+1)%(m+2), limit=2+lower;
    const start=Array.from({length:180},(_,i)=>(17*i+23*m+selector)%89);
    start[1]=0; start[2]=1; start[4]=base; start[5]=base+m+8; start[6]=m;
    start[19]=selector===0 ? 6:0;
    const around=[0,-1,0,1][selector];
    const label=start[base+a]; start[15]=Math.max(0,label+around);
    function run(regs, reals, pc, stop) {
      const path=[];
      while(pc!==stop) {
        if(path.length>=17) throw Error("control path length");
        path.push(pc);
        const [operation,i,j,k,l]=ops[pc++-83];
        switch(operation) {
          case "ask":
            if(Math.min(limit,regs[i])!==Math.min(limit,m)) throw Error("wrong truncated query size");
            regs[j]=a; regs[k]=b; break;
          case "nplus": regs[i]=regs[j]+regs[k]; break;
          case "nminus": regs[i]=Math.max(0,regs[j]-regs[k]); break;
          case "nload": regs[i]=regs[regs[j]]; break;
          case "nstore": regs[regs[i]]=regs[j]; break;
          case "nset": regs[i]=j; break;
          case "rminus": reals[i]=reals[j]-reals[k]; break;
          case "branchN": pc=regs[i]<=regs[j] ? k:l; break;
          default: throw Error("unhandled operation "+operation);
        }
      }
      instructions+=path.length;
      return path;
    }
    const chosen=start[19]===0 && start[base+a]===start[15] ? b:a;
    const result=start.slice(), reals=Array.from({length:32},(_,i)=>i*11-30);
    const keepReal=reals.slice();
    const path=run(result,reals,83,99);
    if(path.length>13 || result[14]!==chosen || result[16]!==start[base+chosen] ||
       result[15]!== (start[19]===0?start[15]:start[base+b]) || result[19]!==0 ||
       !result.every((v,i)=>[9,10,11,12,13,14,15,16,19].includes(i)||v===start[i]) ||
       !reals.every((v,i)=>v===keepReal[i])) throw Error("AskFinished");
    branches.set(path.join(" "),1+(branches.get(path.join(" "))||0));
    ++askInputs;
    if(a>=m || b>=m) ++oversize;
    for(let mode=0;mode<3;++mode) {
      const before=result.slice(), rawR=reals.slice(), oldR=reals.slice();
      before[18]=mode;
      if(mode===1) before[5]=base+chosen-mode;
      if(before[5]<32) continue;
      const out=before[5]+before[18], last=base+Math.max(0,m-1), slot=base+chosen;
      if(out===last) continue;
      const after=before.slice();
      const steps=run(after,rawR,99,39);
      if(steps.length!==10 || after[6]!==Math.max(0,m-1) || after[18]!==before[18]+1 ||
         rawR[3]!==oldR[3]-oldR[1] || !rawR.every((v,i)=>i===3||v===oldR[i])) throw Error("RemoveFinished controls");
      for(let i=0;i<after.length;++i) {
        if(i<32 && [6,9,17,18].includes(i)) continue;
        const wanted=i===slot?before[last]:i===out?before[16]:before[i];
        if(after[i]!==wanted) throw Error("RemoveFinished frame");
      }
      ++removeInputs; if(slot===out) ++overlap; if(!m) ++empty;
    }
  }
  if(branches.size!==4 || !overlap || !empty || !oversize) throw Error("required branch and boundary coverage");
  return {ask_states:askInputs,remove_states:removeInputs,physical_instructions:instructions,
    ask_control_paths:Object.fromEntries(branches),slot_overlaps_output:overlap,
    zero_active_size:empty,oracle_answers_outside_index_range:oversize};
}

if (typeof module!=="undefined" && require.main===module) {
  const fs=require("node:fs"), path=require("node:path");
  const src=fs.readFileSync(process.argv[2] || path.join(__dirname,"..","Program.lean"),"utf8");
  process.stdout.write(JSON.stringify(replay(src),null,2)+"\n");
}
