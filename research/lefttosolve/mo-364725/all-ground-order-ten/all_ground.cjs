// Generate all reduced nonsparse square candidates, in every simplex dimension.
// Usage: node all_ground.cjs ORDER PART MODULUS | ./audit
"use strict";
const [order,part=0,mod=1]=process.argv.slice(2).map(Number);
if(!Number.isInteger(order)||order<8||order>10||!Number.isInteger(mod)||mod<1||!Number.isInteger(part)||part<0||part>=mod)
    throw Error("expected order 8–10 and a valid partition");
function bits(mask) {
    const indices = [];
    for (; mask; mask &= mask - 1) indices.push(31 - Math.clz32(mask & -mask));
    return indices;
}
function degree(mask) {
    let count = 0;
    for (; mask; mask &= mask - 1) ++count;
    return count;
}
function union(rows) {
    return rows.reduce((total, row) => total | row, 0);
}
function nextPermutation(items, start, end) {
    let pivot = end - 2;
    while (pivot >= start && items[pivot] >= items[pivot + 1]) --pivot;
    if (pivot >= start) {
        let successor = end - 1;
        while (items[successor] <= items[pivot]) --successor;
        [items[pivot], items[successor]] = [items[successor], items[pivot]];
    }
    for (let l = Math.max(pivot + 1, start), r = end - 1; l < r; ++l, --r) {
        [items[l], items[r]] = [items[r], items[l]];
    }
    return pivot >= start;
}
function canonical(original) {
    const core=original.reduce((a,b)=>a&b);
    const varying=bits(union(original)&~core);
    const rows=original.map(r=>{
        let value=0;
        for(let i=0;i<varying.length;++i) if(r&(1<<varying[i])) value|=1<<i;
        return value;
    });
    const n = 32 - Math.clz32(union(rows));
    const occurrences = Array(n).fill(0);
    const pair = Array.from({length:n}, () => Array(n).fill(0));
    for (const row of rows) {
        const members = bits(row);
        for (const v of members) {
            ++occurrences[v];
            for (const w of members) if (w !== v) ++pair[v][w];
        }
    }
    const signatures = occurrences.map((k,v) =>
        String.fromCharCode(65 + k, ...pair[v].sort((a,b) => a-b).map(x => 65 + x)));
    const ord = Array.from({length:n}, (_,i) => i).sort((a,b) =>
        signatures[a] < signatures[b] ? -1 : signatures[a] > signatures[b] ? 1 : a-b);
    const groups = [];
    const rowSet = new Set(rows);
    function symmetricClass(i, j) {
        if (j-i < 4) return false;
        for (let l = i+1; l < j; ++l) {
            const a = 1 << ord[i], b = 1 << ord[l];
            for (const row of rows) {
                if (!!(a & row) !== !!(b & row) && !rowSet.has(row ^ a ^ b)) return false;
            }
        }
        return true;
    }
    for (let i=0; i<n;) {
        let j=i+1;
        while (j<n && signatures[ord[i]]===signatures[ord[j]]) ++j;
        // Permutations in a full symmetric automorphism group give identical codes.
        if (j-i>1 && !symmetricClass(i,j)) groups.push([i,j]);
        i=j;
    }
    let best;
    do {
        const perm = Array(n);
        for (let i=0; i<n; ++i) perm[ord[i]] = 1 << i;
        const image = rows.map(row => {
            let value=0;
            for (; row; row &= row-1) value |= perm[31-Math.clz32(row & -row)];
            return value;
        }).sort((a,b) => a-b);
        const encoding = String.fromCharCode(...image.flatMap(x=>[512+(x>>>9),512+(x&511)]));
        if (best === undefined || encoding < best) best = encoding;
    } while (groups.some(([i,j]) => nextPermutation(ord,i,j)));
    return best;
}
function candidates(rows, last) {
    const used = union(rows);
    // Connected growth introduces at most one fresh label.
    const available = used | (1 << (32-Math.clz32(used)));
    const extra = new Set();
    if (!last) {
        for (const row of rows) {
            for (const lost of bits(row)) for (const gained of bits(available & ~row))
                extra.add((row ^ (1 << lost)) | (1 << gained));
        }
    } else {
        // A nonsparse final row uses at least two columns, each containing another row.
        for (let i=0; i<rows.length; ++i) for (let j=0; j<i; ++j) {
            const a=rows[i], b=rows[j], shared=a&b, diff=degree(a & ~b);
            if (diff === 1) {
                for (const v of bits(available & ~(a|b))) extra.add(shared | (1<<v));
            } else if (diff === 2) {
                for (const x of bits(a & ~b)) for (const y of bits(b & ~a))
                    extra.add(shared | (1<<x) | (1<<y));
            }
        }
    }
    for (const row of rows) extra.delete(row);
    return extra;
}
function viable(rows) {
    const columns = new Map();
    for (let i=0; i<rows.length; ++i) for (let j=0; j<i; ++j) {
        if (degree(rows[i]^rows[j]) !== 2) continue;
        const col = rows[i] | rows[j];
        columns.set(col, (columns.get(col) || 0) | (1<<i) | (1<<j));
    }
    if (columns.size < rows.length) return false;
    let once=0, twice=0;
    for (const incidence of columns.values()) {
        twice |= once & incidence;
        once |= incidence;
    }
    return twice === (1<<rows.length)-1;
}
function decode(key) {
    const rows=[];
    for(let j=0;j<key.length;j+=2) rows.push(((key.charCodeAt(j)-512)<<9) | (key.charCodeAt(j+1)-512));
    return rows;
}

// Every final row must use two distinct physical cofaces. Grow first at
// an unsatisfied row if one exists: every final support extending this
// embedding supplies at least one of the permitted new neighbours.
function forcedMoves(rows) {
  const cofaces=rows.map(()=>new Set());
  for(let i=0;i<rows.length;i++) for(let j=0;j<i;j++) {
    if(degree(rows[i]^rows[j])===2) {
      const c=rows[i]|rows[j];cofaces[i].add(c);cofaces[j].add(c);
    }
  }
  const minimum=Math.min(...cofaces.map(s=>s.size));
  if(minimum>=2)return candidates(rows,rows.length===order-1);
  if(minimum+order-rows.length<2)return [];
  const rowSet=new Set(rows),used=union(rows),available=used|(1<<(32-Math.clz32(used)));
  let best=null;
  for(let i=0;i<rows.length;i++) if(cofaces[i].size===minimum) {
    const moves=[];
    for(const lost of bits(rows[i]))for(const gained of bits(available&~rows[i])) {
      const col=rows[i]|(1<<gained);
      const next=col^(1<<lost);
      if(!cofaces[i].has(col)&&!rowSet.has(next))moves.push(next);
    }
    if(best===null||moves.length<best.length)best=moves;
  }
  return best;
}
// Three different facets of one physical five-set are all equivalent.
// Suppressing the common vertices turns three facets of one simplex into the three edges of a triangle.
function restoreCommon(rows) {
    const whole=1<<(32-Math.clz32(union(rows)));
    return rows.map(r=>r|whole);
}
let previous = new Set([canonical([3,5,6])]);
for(let k=4;k<order;k++) {
  const next=new Set();let tries=0;
  for(const key of previous) {
    const rows=restoreCommon(decode(key));
    for(const r of forcedMoves(rows)) {
      rows.push(r);next.add(canonical(rows));rows.pop();tries++;
    }
  }
  if(k===7&&mod>1) {
    const all=Array.from(next).sort();previous=new Set(all.filter((_,i)=>i%mod===part));
    console.error("seed partition",part,mod,all.length,previous.size);
  } else previous=next;
  console.error("level",k,"trials",tries,"distinct",previous.size);
}
const {writeSync}=require("node:fs");
function emit(s) {
  const buf=Buffer.from(s);
  for(let offset=0;offset<buf.length;) offset+=writeSync(1,buf,offset,buf.length-offset);
}
let out="",examined=0,accepted=0;
for(const key of previous) {
  const rows=decode(key);
  const distinct=new Set();
  for(const r of forcedMoves(rows)) {
    rows.push(r);examined++;
    if(viable(rows))distinct.add(canonical(rows));
    rows.pop();
  }
  for(const final of distinct){
    out+=decode(final).join(" ")+"\n";accepted++;
    if(out.length>32768){emit(out);out="";}
  }
}
if(out)emit(out);
console.error("final",part,mod,"candidate",examined,"accepted including interparent repetitions",accepted);

