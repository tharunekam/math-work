function verifyTreeElimination() {
  function det(matrix) {
    const n = matrix.length;
    if (n === 0) return 1;
    if (n === 1) return matrix[0][0];
    let result = 0;
    for (let j = 0; j < n; j++) if (matrix[0][j]) {
      const smaller = matrix.slice(1).map(r => r.filter((_, col) => col !== j));
      result += (j % 2 ? -1 : 1) * matrix[0][j] * det(smaller);
    }
    return result;
  }
  // Tree edges by chambers, with the root chamber omitted.
  const base = [[1,-1,0],[0,1,-1],[0,0,1]];
  let acyclic = 0, deadCycle = 0, doubled = 0, singular = 0;
  function square(A, B) {
    return base.map((r,i) => r.concat(A[i])).concat(B.map((r,i) => r.concat(base[i])));
  }
  function edge(i,j,v) {
    return Array.from({length:3}, (_,r) => Array.from({length:3}, (_,c) => i===r && j===c ? v : 0));
  }
  const zero = edge(-1,-1,0);
  for (let r=0;r<3;r++) for (let c=0;c<3;c++) for (const s of [-1,1]) {
    const A=edge(r,c,s);
    if (det(square(A,zero)) !== 1) throw Error("one-way intersection");
    acyclic++;
    for(let u=0;u<3;u++) for(let v=0;v<3;v++) for(const t of [-1,1]) {
      const B=edge(u,v,t), actual=det(square(A,B));
      // base inverse has ones precisely in the upper triangle.
      const expected=1 - (c<=u ? 1 : 0)*(v<=r ? 1 : 0)*s*t;
      if(actual!==expected) throw Error("rank-one cyclic contact");
      if(actual===1) deadCycle++;
      else if(actual===2) doubled++;
      else if(actual===0) singular++;
      else throw Error("unexpected minor");
    }
  }
  return {acyclic, dead_cycle:deadCycle, doubled, singular};
}

console.log(JSON.stringify(verifyTreeElimination(), null, 2));
