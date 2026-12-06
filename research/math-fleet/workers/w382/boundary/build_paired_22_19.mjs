/** Reproduce a complete interval of low-six-bit classes of the 19-point half. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {existsSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {boundaryBank, compatibleCensus, mixedProjection, orthogonalTree, reflect45} from './pair_search.mjs';

const digest = bytes => createHash('sha256').update(bytes).digest('hex');
function survivorFamily(other, demand, firstPrefix, stopPrefix, depth, caps, fixtures) {
  const bank=boundaryBank(other),tree=orthogonalTree(bank),size=2**22,full=size-1;
  const up=new Uint8Array(size),down=new Uint8Array(size);
  for(let i=0;i<other.length;i++){up[bank.end[i]]=1;down[full^bank.ban[i]]=1;}
  for(let b=1;b<size;b*=2)for(let a=0;a<size;a+=2*b)for(let q=a+b;q<a+2*b;q++){
    up[q]|=up[q-b];down[q-b]|=down[q];
  }
  const specs=fixtures.sites;
  const planes=specs.map(s=>mixedProjection(bank,...s));
  const stats=[];
  for(let prefix=firstPrefix;prefix<stopPrefix;prefix++){
    const witnesses=[];
    const before=tree.stats.nodes,leaves=tree.stats.leafComparisons;
    const result=compatibleCensus(other,demand,caps,(w,end,ban)=>{
      tree.query(end,ban,i=>{
        const left=other[i],bits=BigInt(left)|(BigInt(reflect45(w))<<45n);
        for(let d=1n;3n*d<90n;d++){
          const hit=bits&(bits>>d)&(bits>>(2n*d))&(bits>>(3n*d));
          if(!hit)continue;
          const a=(hit&-hit).toString(2).length-1;
          if(a+Number(d)>=45||a+2*Number(d)<45)throw Error('noncentral witness');
          witnesses.push([left,w,a,Number(d)]);return;
        }
        throw Error('genuine counterexample: '+left+','+w);
      });
    },{depth,required:prefix,signals:{forward:down,backward:up},planes,checkBan:true});
    witnesses.sort((p,q)=>p[0]-q[0]||p[1]-q[1]);
    const txt=witnesses.map(x=>x.join(' ')).join('\n')+(witnesses.length?'\n':'');
    const record={prefix,nodes:result.nodes,small:result.capacity,forward:result.missing_forward,
      reverse:result.missing_reverse,mixed:result.mixed,forced:result.physically_forced,emitted:result.emitted,
      orthogonal_nodes:tree.stats.nodes-before,orthogonal_comparisons:tree.stats.leafComparisons-leaves,
      pairs:witnesses.length,sha256:digest(Uint8Array.from(txt,c=>c.charCodeAt(0)))};
    fixtures.save(record,txt); stats.push(record);
  }
  return stats;
}
const first = Number(process.argv[2]), stop = Number(process.argv[3]), destination = process.argv[4];
assert(Number.isInteger(first) && Number.isInteger(stop) && 0 <= first && first < stop && stop <= 64);
const recipe = JSON.parse(readFileSync(new URL('paired-22-19/plan.json',import.meta.url)));
const left=[];
physicalWords(22,w=>left.push(w));
assert.equal(left.length,265779);
if (destination) mkdirSync(destination,{recursive:true});
const fixtures = {
  sites:recipe.feature_projections,
  save(record,text) {
    const path=new URL('paired-22-19/block-'+String(record.prefix>>>3).padStart(2,'0')+'.json',import.meta.url);
    if (existsSync(path)) {
      const rows=JSON.parse(readFileSync(path));
      assert.deepEqual(record,rows[record.prefix%8]);
    }
    if (destination) writeFileSync(join(destination,'witnesses-'+record.prefix+'.tsv'),text);
    console.log(JSON.stringify(record));
  }
};
survivorFamily(left,19,first,stop,6,exactCap23(),fixtures);
