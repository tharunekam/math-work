function checkRounds(source, n, alphabet, firstCode, lastCode) {
  const segment = source.split("-- outer at 39")[1].split("-- Append the selected label")[0];
  const instructions = Array.from(segment.matchAll(/^\s*\.(\w+)\s+((?:\d+\s*)+),/gm),
    match => [match[1], ...match[2].trim().split(/\s+/).map(Number)]);
  if (instructions.length !== 60) throw Error("Expected physical instructions 39 through 98");
  const counts = {boards:0, rounds:0, queryEntries:0, optimumEndpointPairs:0, physicalTicks:0,
    firstRounds:0, pinnedRounds:0, reversedSelections:0, maximumPrepareTicks:0, maximumAskTicks:0};
  function permutations(xs) {
    if (!xs.length) return [[]];
    return xs.flatMap((x, i) => permutations(xs.filter((_,j) => j !== i)).map(p => [x,...p]));
  }
  const order = Array.from({length:n}, (_,i) => i);
  const indexPerms = Array.from({length:n+1}, (_,k) => permutations(order.slice(0,k)));
  const contexts = [];
  for (const tour of [false,true]) for (let mask=0; mask<2**n; ++mask) {
    const vertices = order.filter(x => mask & 2**x);
    if (vertices.length<2 || (tour && vertices.includes(n-1))) continue;
    // A deliberately noncanonical buffer order exercises the external-label map.
    const U = vertices.slice(1).reverse().concat(vertices[0]);
    const lost = order.filter(v => !vertices.includes(v) && (!tour || v!==n-1));
    if (!lost.length) contexts.push({tour,U,first:true,a:0,b:0});
    else for (const a of lost) for (const b of U) contexts.push({tour,U,first:false,a,b});
  }
  function execute(N,R,Q,pc,stop,E,ans) {
    let ticks=0;
    while (pc!==stop) {
      if (++ticks>4096) throw Error("machine did not return");
      const [opcode,i,j,k,l]=instructions[pc++-39];
      switch(opcode) {
        case "branchN": pc=N[i]<=N[j]?k:l; break;
        case "nset": N[i]=j; break;
        case "nplus": N[i]=N[j]+N[k]; break;
        case "nload": N[i]=N[N[j]]; break;
        case "rtimes": R[i]=R[j]*R[k]; break;
        case "rplus": R[i]=R[j]+R[k]; break;
        case "rminus": R[i]=R[j]-R[k]; break;
        case "readWeight": R[i]=E[N[j]][N[k]]; break;
        case "queryEntry": Q[N[i]][N[j]]=R[k]; break;
        case "ask": if(!ans || N[i]!==Q.length) throw Error("oracle size"); N[j]=ans[0];N[k]=ans[1];break;
        default: throw Error("unsupported physical opcode "+opcode);
      }
    }
    return ticks;
  }
  for (let code=firstCode;code<lastCode;++code) {
    const E=order.map(i=>order.map(j=>i===j?(i%3)-1:0));
    let digits=code;
    for(let i=0;i<n;++i) for(let j=i+1;j<n;++j) {
      E[i][j]=E[j][i]=alphabet[digits%alphabet.length];
      digits=Math.floor(digits/alphabet.length);
    }
    const D=1+E.flat().reduce((s,x)=>s+x*x,0);
    ++counts.boards;
    for (const {tour,U,first,a,b} of contexts) {
      const m=U.length, M=(6*m+1)*(3*D+1), base=n+64;
      const N=Array.from({length:base+3*n+10},(_,i)=>(i*19+code)%137);
      const R=Array.from({length:20},(_,i)=>(i*31-code)%103);
      Object.assign(N,{0:n,1:0,2:1,3:n-1,4:base,5:base+n,6:m,15:b,16:a,18:n-m,19:Number(first),20:Number(tour)});
      Object.assign(R,{1:1,3:m,4:3*D+1,7:6});
      U.forEach((v,i)=>{N[base+i]=v;});
      const N0=N.slice(),R0=R.slice();
      const h=(i,j)=>E[i][j]-(tour?E[n-1][i]+E[n-1][j]:0);
      const q=(i,j)=>h(i,j)-(first?0:h(a,i)+h(a,j))+(first?0:(i===b?M:0)+(j===b?M:0));
      const Q=U.map(()=>U.map(()=>null));
      const fill=execute(N,R,Q,39,83,E,null);
      if(fill>m*(7+33*m)+6 || !N.every((v,i)=>i>=7&&i<=11 || v===N0[i])
           || !R.every((v,i)=>i===6 || i>=8 || v===R0[i])) throw Error("prepare_query frame or bound");
      for(let i=0;i<m;i++) for(let j=0;j<m;j++) if(Q[i][j]!==q(U[i],U[j])) throw Error("MatrixFor");
      let qMin=Infinity, targetMin=Infinity;
      const returns=new Set(), admissible=new Set();
      for(const p of indexPerms[m]) {
        let qc=0, cost=first?0:h(a,U[p[0]]);
        for(let i=1;i<m;i++) {qc+=Q[p[i-1]][p[i]];cost+=h(U[p[i-1]],U[p[i]]);}
        const pair=p[0]*m+p[m-1];
        if(qc<qMin) {qMin=qc;returns.clear();} if(qc===qMin) returns.add(pair);
        if(!first && U[p[m-1]]!==b) continue;
        if(cost<targetMin) {targetMin=cost;admissible.clear();} if(cost===targetMin) admissible.add(pair);
      }
      for(const pair of returns) {
        const ans=[Math.floor(pair/m),pair%m];
        const t=N.slice(), real=R.slice();
        const ask=execute(t,real,Q,83,99,E,ans);
        const iout=t[14], terminal=t[15];
        if(ask>13 || t[16]!==U[iout] || !admissible.has(iout*m+U.indexOf(terminal)) ||
           !real.every((v,i)=>v===R[i])) throw Error("choose_query");
        ++counts.optimumEndpointPairs;counts.physicalTicks+=ask;
        counts.maximumAskTicks=Math.max(counts.maximumAskTicks,ask);
        if(!first && ans[0]!==iout) ++counts.reversedSelections;
      }
      counts.physicalTicks+=fill;counts.maximumPrepareTicks=Math.max(counts.maximumPrepareTicks,fill);
      ++counts.rounds;counts.queryEntries+=m*m;if(first)++counts.firstRounds;else ++counts.pinnedRounds;
    }
  }
  return counts;
}

if (require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const crypto = require("node:crypto");
  const code = fs.readFileSync(process.argv[2] || path.join(__dirname,"../Program.lean"),"utf8");
  const source_sha256 = crypto.createHash("sha256").update(code).digest("hex");
  const rows = [[2,[-1,0,1]],[3,[-1,0,1]],[4,[-1,0,1]],[5,[-1,1]]].map(([n, weights]) => {
    const boards = weights.length ** (n*(n-1)/2);
    return {n, off_diagonal_weights:weights, ...checkRounds(code,n,weights,0,boards)};
  });
  console.log(JSON.stringify({source_sha256, rows},null,2));
}
