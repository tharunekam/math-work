function wholeTrajectories(program, n, alphabet, start, end) {
  function decode(tour) {
    const code = program.replace("(if tour then 1 else 0)", tour?"1":"0");
    const ops = [...code.matchAll(/^\s*\.(\w+)\s+([\d ]+)[,\]]/gm)].map(m=>[m[1],...m[2].trim().split(/\s+/).map(Number)]);
    if(ops.length!==217) throw Error("incorrect code length");
    return ops;
  }
  const modes=[decode(false),decode(true)];
  function perm(xs) {
    if(!xs.length) return [[]];
    return xs.flatMap((x,i)=>perm(xs.filter((_,j)=>i!==j)).map(p=>[x,...p]));
  }
  const V=Array.from({length:n},(_,i)=>i), perms=Array.from({length:n+1},(_,k)=>perm(V.slice(0,k)));
  const out={boards:0, modeCases:0, completeTrajectories:0,pathTrajectories:0,cycleTrajectories:0, distinctOptimalOutputs:0,
    oracleReplyBranches:0,physicalInstructions:0, maxPathTicks:0,maxCycleTicks:0, allTiedQueries:0};
  for(let code=start;code<end;code++) {
    ++out.boards;
    const E=V.map(i=>V.map(j=>i===j ? i%3-1 : 0));
    let z=code;
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) {E[i][j]=E[j][i]=alphabet[z%alphabet.length];z=Math.floor(z/alphabet.length);}
    const pairCost=(w,p)=>p.slice(1).reduce((v,x,i)=>v+w[p[i]][x],0);
    for(const tour of [false,true]) {
      if(tour && n<3) continue;
      ++out.modeCases;
      const opt=Math.min(...perms[n].map(p=>pairCost(E,p)+(tour?E[p[n-1]][p[0]]:0)));
      const finalOrders=new Set(), ops=modes[Number(tour)], cap=(n+1)**7;
      function run(pc,N,R,Q,ticks) {
        while(pc<ops.length) {
          if(++ticks>cap) throw Error("polynomial fuel exhausted");
          ++out.physicalInstructions;
          const [ins,i,j,k,l]=ops[pc++];
          switch(ins) {
            case "branchN": pc=N[i]<=N[j]?k:l;break;
            case "nset":N[i]=j;break;
            case "nplus":N[i]=N[j]+N[k];break;
            case "nminus":N[i]=Math.max(0,N[j]-N[k]);break;
            case "nload":N[i]=N[N[j]];break;
            case "nstore":N[N[i]]=N[j];break;
            case "rconst":R[i]=j;break;
            case "rplus":R[i]=R[j]+R[k];break;
            case "rminus":R[i]=R[j]-R[k];break;
            case "rtimes":R[i]=R[j]*R[k];break;
            case "readWeight":R[i]=E[N[j]][N[k]];break;
            case "queryEntry":Q[N[i]][N[j]]=R[k];break;
            case "ask":{
              const m=Math.min(cap,N[i]);
              let low=Infinity;const answers=new Set();
              for(const p of perms[m]) {
                const cost=p.slice(1).reduce((v,x,l)=>v+Q[Math.min(p[l],x)][Math.max(p[l],x)],0);
                if(cost<low){low=cost;answers.clear();}
                if(cost===low)answers.add(p[0]*m+p[m-1]);
              }
              if(answers.size===m*(m-1))++out.allTiedQueries;
              for(const key of answers) {
                const nums=N.slice();
                nums[j]=Math.floor(key/m);nums[k]=key%m;
                ++out.oracleReplyBranches;
                run(pc,nums,R.slice(),Q.map(row=>row.slice()),ticks);
              }
              return;
            }
            default:throw Error("unknown instruction "+ins);
          }
        }
        if(pc!==217)throw Error("halt address");
        const p=N.slice(0,n);
        if(new Set(p).size!==n||p.some(v=>v<0||v>=n))throw Error("output is not a permutation");
        const cost=pairCost(E,p)+(tour?E[p[n-1]][p[0]]:0);
        if(cost!==opt)throw Error("completed non-optimal output");
        if(tour) {++out.cycleTrajectories;out.maxCycleTicks=Math.max(out.maxCycleTicks,ticks);}
        else {++out.pathTrajectories;out.maxPathTicks=Math.max(out.maxPathTicks,ticks);}
        ++out.completeTrajectories;finalOrders.add(p.join(","));
      }
      const N=Array(192).fill(0);N[0]=n;
      run(0,N,Array(24).fill(0),V.map(()=>V.map(()=>0)),0);
      out.distinctOptimalOutputs+=finalOrders.size;
    }
  }
  return out;
}

if(require.main===module) {
  const fs=require("node:fs"), path=require("node:path");
  const program=fs.readFileSync(process.argv[2]||path.join(__dirname,"../Program.lean"),"utf8");
  const rows=[[2,[-1,0,1]],[3,[-1,0,1]],[4,[-1,0,1]],[5,[-1,1]]].map(([n,weights])=>({
    n,off_diagonal_weights:weights,...wholeTrajectories(program,n,weights,0,weights.length**(n*(n-1)/2))
  }));
  console.log(JSON.stringify(rows,null,2));
}
