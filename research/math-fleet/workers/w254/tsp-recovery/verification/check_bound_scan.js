function verify(programText) {
  const source = programText.split("-- bound_start at 26")[1].split("-- outer at 39")[0];
  const code = Array.from(source.matchAll(/^\s*\.(\w+)\s+((?:\d+\s*)+),/gm),
    match => [match[1], ...match[2].trim().split(/\s+/).map(Number)]);
  if (code.length !== 13) throw new Error("Expected the 13 physical instructions at PCs 26–38");
  let steps = 0, boards = 0, readChecks = 0;
  for (let n = 0; n <= 32; ++n) for (let sample = 1; sample <= 4; ++sample) {
    const initialN = Array.from({length: 180}, (_, a) => (sample + a*57) % 113);
    const initialR = Array.from({length: 180}, (_, a) => BigInt((a*37 - sample*23) % 103));
    initialN[0] = n; initialN[2] = 1;
    initialR[1] = 1n; initialR[2] = 3n; initialR[5] = 1n;
    const nat = Array.from(initialN), real = Array.from(initialR);
    const w = (i,j) => BigInt(((i+1)*17 + (j+1)*31 + (i+1)*(j+2)*sample*3) % 73 - 36);
    const E = (i,j) => w(Math.min(i,j),Math.max(i,j));
    let sum = 1n;
    for (let i=0; i<n; ++i) for(let j=0; j<n; ++j) sum += E(i,j)**2n;
    let pc=26, ticks=0, cells=0;
    while (pc!==39) {
      const [op,a,b,c,d]=code[pc-26];
      ++pc; ++ticks;
      if (ticks>n*(5+6*n)+4) throw new Error("scan exceeded its exact bound");
      switch(op) {
        case "nset": nat[a]=b; break;
        case "nplus": nat[a]=nat[b]+nat[c]; break;
        case "branchN": pc=nat[a]<=nat[b] ? c : d; break;
        case "readWeight":
          if (nat[b]!==Math.floor(cells/n) || nat[c]!==cells % n) throw new Error("row-major read mismatch");
          ++cells; real[a]=E(nat[b],nat[c]); break;
        case "rtimes": real[a]=real[b]*real[c]; break;
        case "rplus": real[a]=real[b]+real[c]; break;
        default: throw new Error("unrecognized instruction "+op);
      }
    }
    if (ticks!==n*(5+6*n)+4 || cells!==n*n || real[4]!==3n*sum+1n || real[5]!==sum) 
      throw new Error("scan arithmetic or endpoint mismatch");
    if (!nat.every((v,a)=>a===7 || a===8 || v===initialN[a]) ||
        !real.every((v,a)=>[4,5,11].includes(a) || v===initialR[a]))
      throw new Error("scan frame mismatch");
    steps+=ticks; readChecks+=cells; ++boards;
  }
  return {boards,orders:"0 through 32 inclusive",ticks_checked:steps,ordered_input_reads:readChecks,
    fixture:"four signed, asymmetric full input matrices and arbitrary untouched initial registers per order",
    results:"exact row-by-row reads, register 4 = 3D+1, register 5 = D, natural/real frames and exact tick count"};
}
if (typeof module !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const source = fs.readFileSync(process.argv[2] || path.join(__dirname,"..","Program.lean"),"utf8");
  process.stdout.write(JSON.stringify(verify(source),null,2)+"\n");
}
