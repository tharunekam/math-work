import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';

function extremalStructure(representativeTable) {
  const representatives=representativeTable.trimEnd().split(/\r?\n/).slice(1).map(line=>line.split("\t"));
  const summaries=[];
  const counts={rare_matchings:{},least_rare_multiplicity:{},untouched_sites:{},maximum_heavy_clique:{},minimum_matching_multiplicity:{},palette_and_maximum_clique:{}};
  for(const [id,first,size,recorded,original] of representatives){
    let packed=BigInt(original);const groups=Array.from({length:8},()=>[]);
    for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){
      groups[Number(packed&7n)].push([i,j]);
      packed>>=3n;
    }
    const occupied=groups.map((edges,color)=>({color,edges})).filter(entry=>entry.edges.length);
    const rare=occupied.filter(entry=>entry.edges.length<=13);
    if(rare.length!==Number(recorded))throw Error("bad recorded rare count "+id);
    if(rare.length!==3)continue;
    const rareEdges=rare.flatMap(entry=>entry.edges);
    const rareMatchings=rare.filter(({edges})=>new Set(edges.flat()).size===2*edges.length);
    const touched=new Set(rareEdges.flat());
    const untouched=Array.from({length:13},(_,i)=>i).filter(i=>!touched.has(i));
    if(!rareMatchings.length||!untouched.length)throw Error("no matching or no isolated site at "+id);
    let maximum=0,maximumCount=0,firstMask=0;
    for(let mask=0;mask<8192;mask++){
      if(rareEdges.some(([a,b])=>(mask&(1<<a))&&(mask&(1<<b))))continue;
      let bits=0;
      for(let remaining=mask;remaining;remaining&=remaining-1)bits++;
      if(bits>maximum){maximum=bits;maximumCount=1;firstMask=mask;}
      else if(bits===maximum)maximumCount++;
    }
    const min=Math.min(...rare.map(entry=>entry.edges.length));
    const matchingMinimum=Math.min(...rareMatchings.map(entry=>entry.edges.length));
    const categories={rare_matchings:rareMatchings.length,least_rare_multiplicity:min,
      untouched_sites:untouched.length,maximum_heavy_clique:maximum,
      minimum_matching_multiplicity:matchingMinimum,palette_and_maximum_clique:occupied.length+":"+maximum};
    for(const [name,key] of Object.entries(categories))counts[name][key]=(counts[name][key]??0)+1;
    summaries.push([id,first,size,occupied.length,rare.map(entry=>entry.color).join(","),
      rare.map(entry=>entry.edges.length).join(","),rareMatchings.map(entry=>entry.color).join(","),
      untouched.join(","),maximum,firstMask,maximumCount].join("\t"));
  }
  return {table:"orbit\tfirst_word\tinventory_count\tpalette\trare_colours\trare_frequencies\tmatching_colours\tuntouched_sites\tmaximum_heavy_clique\twitness_mask\tmaximum_clique_count\n"+summaries.join("\n")+"\n",
    receipt:{scope:"The three-rare-colour representatives in the 10,099-word inventory",input_classes:representatives.length,extremal_classes:summaries.length,
      induced_vertex_subsets_checked:8192*summaries.length,categories:counts,failures:0}};
}

const root=new URL('../receipts/thirteen-word-orbits/',import.meta.url);
const {table,receipt}=extremalStructure(readFileSync(new URL('representatives.tsv',root),'utf8'));
assert.equal(table,readFileSync(new URL('three-rare-structure.tsv',root),'utf8'));
console.log(JSON.stringify(receipt,null,2));
