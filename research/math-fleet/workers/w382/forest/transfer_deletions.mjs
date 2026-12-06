/** Reuse an original 22-point dual on a 21-point half after deleting one selected site. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {geometricRows} from './compress_duals.mjs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from '../boundary/prefix_maxima.mjs';
import {projectedDownset} from '../boundary/crossing_split_domain.mjs';

const read = path => readFileSync(new URL(path,import.meta.url));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');

export function qualifiedDeletions(rows,tree,word) {
  const sites=[];
  for(let j=0;j<45;j++) if(Math.floor(word/2**j)%2) sites.push(j);
  if(sites.length!==22) throw Error('source must have 22 selected sites');
  let keep=sites.slice();
  function visit(node,taken,off){
    if(node[0]==='s'){
      const index=node[1];if(index<0||index>=45||taken.includes(index)||off.includes(index))throw Error('bad pivot');
      visit(node[2], [...taken,index],off);
      visit(node[3],taken,[...off,index]);return;
    }
    if(!['l','r'].includes(node[0])) throw Error('invalid leaf');
    const denom=node[1], coefficients=new Float64Array(90);let cost=0;
    for(const item of node[2]){
      const [index,mult]=node[0]==='l'?[item,1]:item;
      if(!Number.isSafeInteger(mult)||mult<1)throw Error('invalid multiplicity');
      const row=rows[index];cost+=row.capacity*mult;
      for(const point of row.points)coefficients[point]+=mult;
    }
    if(!Number.isSafeInteger(cost)||!Number.isSafeInteger(denom)||denom<1)throw Error('dual arithmetic');
    let rightSlack=0,rightBonus=0;
    for(let j=0;j<45;j++) {
      if(!off.includes(j))rightSlack+=Math.max(0,denom-coefficients[45+j]);
      if(taken.includes(j))rightBonus+=Math.max(0,coefficients[45+j]-denom);
    }
    // Deleting a selected left site adds the denominator minus its coefficient
    // to the strict inequality's margin. The right-side branches stay fixed.
    const leftPrice=sites.reduce((sum,j)=>sum+coefficients[j],0);
    const extra=leftPrice+19*denom+rightBonus-cost-rightSlack-1;
    if(!Number.isSafeInteger(extra)||extra<0)throw Error('original 22-point leaf failed');
    keep=keep.filter(j=>coefficients[j]<=extra+denom);
  }
  visit(tree,[],[]);
  return keep;
}

const manifest=JSON.parse(read('./deletion-transfer.json'));
const seeds=JSON.parse(read('../boundary/pruned-projections.json'))['21'];
const covered=projectedDownset(seeds), ban=numericTriple();
const parents=[], allDeletions=new Float64Array(265779*22);
const transfers=new Float64Array(manifest.edges);
let edge=0, anyEdge=0;
const rows=geometricRows();
for(const range of manifest.ranges){
  const id=String(range.index).padStart(2,'0');
  const receipt=JSON.parse(read('./full22/receipt-'+id+'.json'));
  const packed=read('./full22/certificate-'+id+'.jsonl.gz');
  assert.equal(sha(packed),receipt.compressed_archive_sha256);
  const raw=gunzipSync(packed);
  assert.equal(sha(raw),receipt.compressed_sha256);
  assert.equal(sha(raw),range.compressed_sha256);
  const records=raw.toString('utf8').trimEnd().split('\n');
  assert.equal(parents.length,range.first);
  assert.equal(records.length,range.stop-range.first);
  const maskBytes=Buffer.alloc(8*records.length), histogram=Array(23).fill(0);
  for(const [i,line] of records.entries()){
    const [w,tree]=JSON.parse(line);
    parents.push(w);
    const valid=qualifiedDeletions(rows,tree,w);
    histogram[valid.length]++;
    maskBytes.writeBigUInt64LE(BigInt(valid.reduce((sum,j)=>sum+2**j,0)),8*i);
    for(const j of valid) transfers[edge++]=w-2**j;
    for(let j=0;j<45;j++) if(Math.floor(w/2**j)%2) allDeletions[anyEdge++]=w-2**j;
  }
  assert.deepEqual(histogram,range.hist);
  assert.equal(sha(maskBytes),range.mask_sha256);
}
let parent=0;
physicalWords(22,word=>assert.equal(parents[parent++],word));
assert.equal(parent,265779);
assert.equal(edge,transfers.length);
assert.equal(anyEdge,allDeletions.length);
transfers.sort(); allDeletions.sort();
const classes=Array.from({length:4096},()=>({physical:0,old:0,deleted:0,union:0}));
const degree=Array(7).fill(0), extensionDegree=Array(7).fill(0);
let next=0, extended=0, oldOnly=0, deletedOnly=0, both=0, neither=0;
physicalWords(21,w=>{
  const first=next, firstPhysical=extended;
  assert.ok(next===edge || transfers[next]>=w);
  assert.ok(extended===anyEdge || allDeletions[extended]>=w);
  while(next<edge && transfers[next]===w) next++;
  while(extended<anyEdge && allDeletions[extended]===w) extended++;
  degree[next-first]++; extensionDegree[extended-firstPhysical]++;
  const certified=next>first, projected=Boolean(covered[4194303^ban(w)]);
  const cls=classes[w%4096];
  cls.physical++; cls.old+=Number(projected); cls.deleted+=Number(certified);
  cls.union+=Number(projected||certified);
  if(projected&&certified)both++;else if(projected)oldOnly++;
  else if(certified)deletedOnly++;else neither++;
});
assert.equal(next,edge);
assert.equal(extended,anyEdge);
assert.deepEqual(extensionDegree,manifest.extension_degree);
assert.deepEqual(degree,manifest.degree);
assert.deepEqual([oldOnly,deletedOnly,both,neither],
  [manifest.old_only,manifest.deleted_only,manifest.both,manifest.neither]);
const complete=classes.flatMap((r,key)=>r.physical && r.physical===r.union?
  [{key,physical:r.physical,old:r.old,deleted:r.deleted}]:[]);
assert.deepEqual(complete,manifest.complete);
console.log(JSON.stringify({parent_halves:parent,geometric_transfers:edge,distinct:deletedOnly+both,
  union:oldOnly+deletedOnly+both,complete_nonempty_classes:complete.length}));
