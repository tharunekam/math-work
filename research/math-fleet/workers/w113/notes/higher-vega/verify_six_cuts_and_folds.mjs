import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

function main(original) {
  const bound = createHash("sha256").update(original).digest("hex");
  if (bound !== "7c8663944199cc3efd5fcdd06e3752ea55c8a0c85dd03afe39664673506cd39e") throw Error("different canonical H1/H2 source");
  function need(p, reason) { if (!p) throw Error(reason); }
  const n = 16, all = 65535, bit = (m, i) => (m >>> i) & 1;
  function size(m) { let n = 0; while (m) { n++; m &= m - 1; } return n; }
  function edge(i, j) {
    if (i >= 8 && j < 8) [i, j] = [j, i];
    if (j < 8) { const d = (j + 8 - i) % 8; return d >= 3 && d <= 5; }
    if (i < 8) return (i < 3 ? [0, 3] : i < 6 ? [4, 1] : [2, 5]).includes(j - 8);
    const a = i - 8, b = j - 8;
    return a < 6 && b < 6 && ((a+1)%6 === b || (b+1)%6 === a)
      || a === 6 && [0,2,4,7].includes(b) || b === 6 && [0,2,4,7].includes(a)
      || a === 7 && [1,3,5,6].includes(b) || b === 7 && [1,3,5,6].includes(a);
  }
  const V = Array.from({length:n}, (_,i) => i);
  const rows = V.map(i => V.reduce((m,j) => m | (+edge(i,j) << j),0));
  const E = V.flatMap(i => V.filter(j => j<i && edge(i,j)).map(j => [i,j]));
  need(E.length === 41 && rows.every((r,i) => !bit(r,i) && V.every(j => bit(r,j) === bit(rows[j],i))), "graph");
  const e = new Int16Array(65536);
  for (let m=1; m<=all; m++) {
    const lowest=m&-m, i=Math.log2(lowest); e[m]=e[m^lowest]+size(rows[i]&(m^lowest));
  }
  const minSingle=Math.min(...Array.from(e,(v,m)=>size(m)===8?v:100));
  const minPair=Math.min(...Array.from(e,(v,m)=>size(m)===8?v+e[all^m]:100));
  const cuts=[];
  for (let m=0; m<32768; m++) if (size(m)===8 && e[m]+e[all^m]===minPair) cuts.push(m);
  need(minSingle===4 && minPair===8 && cuts.length===6,"uniform endpoint minima");
  const C=V.map(i=>V.map(j=>cuts.filter(m=>bit(m,i)===bit(m,j)).length));
  const T=V.flatMap(i=>V.map(j=>[i,j])); // [receiving vertex, relinquishing vertex]
  const L=T.map(([i,j])=>V.reduce((s,v)=>s+(+edge(i,v)-+edge(j,v))*C[j][v],0));
  let pairs=0, maxL=-Infinity, maxLQ=-Infinity, maxLinear=[], maxEnd=[];
  for (let k=0;k<T.length;k++) for(let l=0;l<=k;l++) {
    const [a,b]=T[k], [c,d]=T[l], linear=L[k]+L[l];
    const quad=C[b][d]*(+edge(a,c)-+edge(a,d)-+edge(b,c)+ +edge(b,d));
    if(linear>maxL){maxL=linear;maxLinear=[a,b,c,d];}
    if(linear+quad>maxLQ){maxLQ=linear+quad;maxEnd=[a,b,c,d];}
    need(linear<=60 && linear+quad<=60,"two-control bound");pairs++;
  }
  const folds=[];
  function lowerEdge(i,j) {
    if(i>=5&&j<5)[i,j]=[j,i];
    if(j<5){const d=(j+5-i)%5;return d>=2&&d<=3;}
    if(i<5)return (i<2?[0,3]:i<4?[4,1]:[2,5]).includes(j-5);
    return edge(i+3,j+3);
  }
  for (const [aa,bb] of [[2,2],[1,1],[1,2],[2,1]]) {
    const f=i=>i>=8?i-3:i<3?+(i>=aa):i<6?2+(i-3>=bb):4;
    const lost=[],extra=[];
    for(const i of V)for(const j of V)if(i<j&&edge(i,j)!==lowerEdge(f(i),f(j))) {
      (edge(i,j)?lost:extra).push([i,j]);
    }
    folds.push({left_block_threshold:aa,middle_block_threshold:bb,lost,extra});
  }
  need(folds.slice(0,3).every(x=>x.lost.length===1&&x.extra.length===2),"three single-edge deletions");
  return {canonical_source_sha256:bound, rows, unordered_edges:E.length,
    uniform_half_cost_numerator:minSingle, uniform_combined_cost_numerator:minPair,
    denominator:256, optimal_unlabelled_bisections:cuts, ordered_transfer_atoms:T.length,
    mixed_atom_pairs:pairs, max_linear:maxL,max_linear_plus_quadratic:maxLQ,
    example_linear:maxLinear,example_endpoint:maxEnd,scaled_constant:96,scaled_denominator:3072,
    uniform_l1_radius:"7/125",folds};
}
if (process.argv[1]) {
  console.log(JSON.stringify(main(readFileSync(process.argv[2],"utf8")),null,2));
}
