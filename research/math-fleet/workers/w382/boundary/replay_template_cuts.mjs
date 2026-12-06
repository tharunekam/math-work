/** Rebuild the subset witnesses and check the exact original geometry of the published examples. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';
import {exactCap23} from './raw_split.mjs';
import {boundaryTariffs} from './masked_partition_prices.mjs';
import {projectedDownset} from './crossing_split_domain.mjs';
import {physicalCertificates,suggestionChart} from './template_witnesses.mjs';

const read = path => readFileSync(new URL(path,import.meta.url));
const directory='matrix/central-compatibility/';
const data=JSON.parse(read(directory+'template-cuts.json'));
const assignments=read(directory+'maximal-masked-partitions.tsv').toString().trim().split(/\r?\n/).map(line=>line.trim().split(/\s+/).map(Number));
const seed=JSON.parse(read('pruned-projections.json'));
const caps=JSON.parse(read('../census/maxima-through-45.json')).caps;
const price=boundaryTariffs(exactCap23().subarray(0,2**20),caps).prices;
const excluded=numericTriple();
for (const pop of [21,22]) {
  const rows=seed[pop].map(r=>[r.early,0]).concat(assignments.filter(([k])=>k===40-pop).map(([,w,s])=>[w,s]));
  const chart=suggestionChart(rows.map(row=>row[0]));
  const flags=projectedDownset(seed[pop]);
  const encoded=Buffer.alloc(2*flags.length);
  let accepted=0;
  for(let w=0;w<flags.length;w++){
    flags[w]|=Number(price[w]<=40-pop);
    assert.equal(Boolean(chart.pool[w]),Boolean(flags[w]));
    encoded.writeUInt16LE(chart.pool[w],2*w);
    accepted+=flags[w];
  }
  const lookup={entries:rows.length,reachable_masks:accepted,nodes:chart.dag.length,root:chart.root,
    levels:chart.counts,hints_sha256:createHash('sha256').update(encoded).digest('hex')};
  assert.deepEqual(lookup,data.lookup[pop]);
  const fresh=physicalCertificates(pop,flags,chart.pool,rows,physicalWords,excluded);
  assert.deepEqual(fresh,data.physical_certificates[pop]);
  for(const tree of fresh){
    assert.equal(tree.nodes[tree.root].available,(2**22-1)^excluded(tree.left));
    const used=new Set();
    for(const [index,node] of tree.nodes.entries()){
      if(Object.hasOwn(node,'row')){
        assert.equal(node.available&rows[node.row][0],node.available);
        continue;
      }
      const points=Array.from({length:4},(_,k)=>node.start+k*node.step);
      assert(node.start>=0 && node.step>0 && points[3]<67);
      assert(points.filter(p=>p<45).every(p=>(BigInt(tree.left)>>BigInt(p))&1n));
      const right=points.filter(p=>p>=45).map(p=>p-45);
      assert.equal(node.children.length,right.length);
      right.forEach((site,k)=>{
        const child=node.children[k];
        assert(child<index && node.available&(1<<site));
        assert.equal(tree.nodes[child].available,node.available^(1<<site));
        used.add(child);
      });
    }
    assert.equal(used.size,tree.root);
  }
  console.log(JSON.stringify({population:pop,lookup,physical_examples:fresh.length,
    tree_nodes:fresh.reduce((sum,r)=>sum+r.nodes.length,0)}));
}
