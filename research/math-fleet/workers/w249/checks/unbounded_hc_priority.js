// Independent finite checks of the first-candidate and unrestricted-grid lemmas.
function checkPriority(shape, input, count) {
  const cells = [];
  for (let col = 0; col < (shape[0] || 0); col++)
    for (let row = 0; row < shape.length && col < shape[row]; row++) cells.push([row,col]);
  const t = shape.map((n,i) => Array.from({length:n}, (_,j) => input(i,j)));
  const h = shape.map(n => Array(n).fill(0));
  function trace([i,j], [row,col]) {
    const answer = [[i,j]];
    while (i !== row || j !== col) {
      if (i < row || j < col || j >= shape[i]) throw Error("outside");
      const west = j === col ? null : t[i][j-1], north = i === 0 ? null : t[i-1][j];
      if (north === null && west === null) throw Error("stuck");
      if (north === null || (west !== null && west-1 > north)) j--; else i--;
      answer.push([i,j]);
    }
    return answer;
  }
  function key(path) {
    const q = [...path].reverse();
    return q.slice(1).map(([i],n) => i === q[n][0] ? "0" : "2").join("") + "1";
  }
  const original = JSON.stringify(t);
  count.grids++;
  for (const [row,col] of [...cells].reverse()) {
    const before = t.map(x=>[...x]);
    let i=row,j=col;
    const val=t[i][j], path=[[i,j]];
    for (;;) {
      const r=t[i][j+1], d=t[i+1]?.[j];
      if ((r===undefined || val<=r) && (d===undefined || val<d)) break;
      if (d===undefined || (r!==undefined && r+1<d)) {t[i][j]=r+1;j++;}
      else {t[i][j]=d-1;i++;}
      t[i][j]=val;path.push([i,j]);
    }
    count.insertions++;
    for (const [a,b] of cells)
      if ((i<a || j<b) && before[a][b]!==t[a][b]) throw Error("past endpoint");
    for (let k=row;k<i;k++) h[k][col]=h[k+1][col]+1;
    h[i][col]=col-j;
    const truePath=[...path].reverse(), trueKey=key(truePath);
    for (let k=row;k<shape.length && shape[k]>col;k++) {
      if (h[k][col]>0) continue;
      const l=col-h[k][col], competitor=trace([k,l],[row,col]);
      if (key(competitor)<trueKey) throw Error("priority inversion");
      if (k<i) {
        count.upper++;
        if (!path.some(([r,c])=>r===k && c>l)) throw Error("missing east witness");
      } else if (i<k) {
        count.lower++;
        if (competitor.some(([r,c])=>r<=i && j<c)) throw Error("lower crossed endpoint");
      } else {
        count.equal++;
        if (JSON.stringify(truePath)!==JSON.stringify(competitor)) throw Error("nonreciprocal");
      }
    }
  }
  for (const [row,col] of cells) {
    const qs=[];
    for (let i=row;i<shape.length && shape[i]>col;i++)
      if (h[i][col]<=0) qs.push(trace([i,col-h[i][col]],[row,col]));
    qs.sort((a,b)=>key(a)<key(b)?-1:key(b)<key(a)?1:0);
    const q=qs[0], [[s,l]]=q, special=t[s][l];
    for (let n=1;n<q.length;n++) {
      const [i,j]=q[n-1], [r,c]=q[n]; t[i][j]=t[r][c]+(r<i?1:-1);
    }
    t[row][col]=special;
    for(let k=s;k>row;k--) h[k][col]=h[k-1][col]-1;
    h[row][col]=0;
  }
  if (JSON.stringify(t)!==original || h.some(r=>r.some(v=>v!==0))) throw Error("global replay mismatch");
}

function survey() {
  const count={grids:0,insertions:0,upper:0,lower:0,equal:0};
  const shapes=[[],[1],[4],[1,1,1,1],[2,1],[2,2],[3,1],[3,2],[2,2,1],[3,2,1]];
  const alphabet=[-17,0,23];
  for(const shape of shapes) {
    const n=shape.reduce((a,b)=>a+b,0);
    for(let code=0;code<alphabet.length**n;code++) {
      let v=code;
      checkPriority(shape,()=>{const t=alphabet[v%3];v=Math.floor(v/3);return t},count);
    }
  }
  let state=270482;
  function next(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state;}
  const stress=[[7,6,5,4,3,2,1],[9,8,8,5,4,4,2,1],[8,8,8,8,8]];
  for(const s of stress) for(let j=0;j<256;j++) checkPriority(s,()=>next()%2001-1000,count);
  return count;
}

const counts = survey();
const expected = {grids:2338,insertions:36088,upper:2742,lower:33139,equal:36088};
for (const name of Object.keys(expected)) {
  if (counts[name] !== expected[name]) throw Error("Count mismatch for " + name);
}
console.log(JSON.stringify(counts));
