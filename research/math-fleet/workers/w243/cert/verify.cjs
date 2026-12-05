function auditCertificate(packet) {
  const rows = packet.database;
  const {bound, root_index:root} = packet;
  if (bound !== 16 || packet.minimum_degree !== 3) throw Error('template mismatch');
  let totalPaths = 0, terminalRows = 0, cycleMoves = 0, references = 0;
  const require = (b,msg) => {if (!b) throw Error(msg)};
  const cycleBits = 2 ** 40;
  function readPath(code) {
    const length = code >= cycleBits ? 8 : 4;
    if (length === 8) code -= cycleBits;
    const word = Array.from({length}, () => {
      const v = code % 32;
      code = Math.floor(code / 32);
      return v;
    });
    require(code === 0, 'path overflow');
    return word;
  }
  function matrix(n,edges) {
    const a = Array.from({length:n}, () => Array(n).fill(false));
    for (const [i,j] of edges) {
      require(Number.isInteger(i) && Number.isInteger(j) && i >= 0 && i < j && j < n, 'edge range');
      require(!a[i][j], 'duplicate edge');
      a[i][j] = a[j][i] = true;
    }
    return a;
  }
  function pathOK(a,word) {
    return new Set(word).size === word.length && word.every(v => v >= 0 && v < a.length) &&
      word.slice(1).every((v,i) => a[word[i]][v]);
  }
  function idsIn(mask,n) {
    return Array.from({length:n}, (_,i)=>i).filter(i => (mask & (2**i)) !== 0);
  }
  for (let index=0; index < rows.length; index++) {
    const [n, edges, pivot, denials, moves] = rows[index], a = matrix(n,edges);
    require(0 <= pivot && pivot < n && n <= bound, 'bad pivot/order');
    const known = a[pivot].map((yes,i)=>yes?2**i:0).reduce((x,y)=>x+y, 0);
    require(idsIn(known,n).length < 3, 'nondeficient pivot');
    const forbidden = new Set();
    for (const code of denials) {
      const w = readPath(code);
      require(pathOK(a,w) && w[0] === pivot && !a[pivot][w.at(-1)], 'invalid exclusion');
      require(!forbidden.has(w.at(-1)), 'duplicate exclusion');
      forbidden.add(w.at(-1)); totalPaths++;
    }
    const table = new Map(moves.map(m=>[m[0],m]));
    require(table.size===moves.length, 'duplicate move');
    let legal = 0;
    for (let mask=known; mask<2**n; mask=(mask+1)|known) {
      const ids = idsIn(mask,n), fresh = 3-ids.length;
      if (ids.includes(pivot) || ids.some(v=>forbidden.has(v)) || fresh<0 || n+fresh>bound) continue;
      const m=table.get(mask);
      require(m !== undefined, 'uncovered choice');
      legal++;
      const ext = edges.map(e=>e.slice());
      for (const v of ids) if (!a[pivot][v]) ext.push([Math.min(v,pivot),Math.max(v,pivot)]);
      for (let j=0;j<fresh;j++) ext.push([pivot,n+j]);
      const aa=matrix(n+fresh,ext), aCode=m[1];
      if (aCode % 2 === 1) {
        const w=readPath((aCode-1)/2);
        require(pathOK(aa,w) && aa[w[0]][w.at(-1)], 'invalid closing cycle');
        cycleMoves++;
      } else {
        const target=aCode/2; require(0<=target && target<index,'forward reference');
        const [u,ee]=rows[target];
        let mapCode=BigInt(m[2]);
        const names = !mapCode ? Array.from({length:u},(_,i)=>i) :
          Array.from({length:u},()=>{const v=Number(mapCode%32n);mapCode/=32n;return v});
        require(mapCode===0n && new Set(names).size===u && names.every(v=>v<aa.length),'bad embedding');
        for (const [i,j] of ee) require(aa[names[i]][names[j]],'missing embedded edge');
        references++;
      }
    }
    require(legal===table.size,'extraneous choices');
    if (!legal) terminalRows++;
  }
  const [n,edges]=rows[root];
  require(root===rows.length-1 && n===3 && edges.length===3, 'root is not a triangle');
  return {rows:rows.length, terminal_rows:terminalRows, denied_edges:totalPaths, cycle_moves:cycleMoves,
    backward_references:references, root_is_triangle:true};
}

const {readFileSync}=require('node:fs');
const packet=JSON.parse(readFileSync(process.argv[2] || 'triangle16.json','utf8'));
process.stdout.write(JSON.stringify(auditCertificate(packet),null,2)+'\n');
