import {readFileSync} from 'node:fs';
import {inputTables} from './thirteen-word-orbit-input.mjs';

function verifyOrbitTables(inputTables,representativeTable,certificateTables) {
  function rows(text){return text.trimEnd().split(/\r?\n/).slice(1).map(line=>line.split("\t"));}
  const words=inputTables.flatMap(table=>rows(table).map(record=>record[3]));
  const representatives=rows(representativeTable).map(record=>({
    orbit:Number(record[0]),first:Number(record[1]),size:Number(record[2]),
    rare:Number(record[3]),word:record[4]
  }));
  function graph(word){
    let packed=BigInt(word);
    const site=Array.from({length:13},()=>new Int8Array(13).fill(-1));
    const degree=Array.from({length:13},()=>Array(8).fill(0));
    const counts=Array(8).fill(0);
    for(let a=0;a<13;a++)for(let b=a+1;b<13;b++){
      const c=Number(packed&7n);
      packed>>=3n;site[a][b]=site[b][a]=c;
      degree[a][c]++;degree[b][c]++;counts[c]++;
    }
    const palette=counts.filter(q=>q>0).length;
    if(packed!==0n||counts.slice(0,palette).some(q=>q===0))throw Error("invalid word");
    const hues=Array.from({length:palette},(_,color)=>
      degree.map(row=>row[color]).sort((a,b)=>a-b).join(","));
    return {site,degree,palette,counts,hues,fingerprint:[...hues].sort().join(";")};
  }
  const graphs=representatives.map(r=>graph(r.word));
  const certificate=certificateTables.flatMap(rows);
  const observed=Array(representatives.length).fill(0);
  let comparedEdges=0;
  const rareDistribution={};
  for(const [i,r] of representatives.entries()){
    if(r.orbit!==i||words[r.first]!==r.word)throw Error("incorrect representative source "+i);
    if(graphs[i].counts.filter(q=>q>0&&q<=13).length!==r.rare)throw Error("incorrect rare count "+i);
    rareDistribution[r.rare]=(rareDistribution[r.rare]??0)+1;
  }
  if(certificate.length!==words.length)throw Error("certificate population differs from input");
  for(const [i,record] of certificate.entries()){
    const [index,orbit,sites,colors]=record;
    const root=graphs[Number(orbit)],current=graph(words[i]);
    if(Number(index)!==i || sites.length!==13 || colors.length!==root.palette)throw Error("bad certificate dimensions");
    const siteMap=Array.from(sites,c=>parseInt(c,16)),colorMap=Array.from(colors,Number);
    function permutation(map,size){
      return map.length===size && new Set(map).size===size &&
        map.every(x=>Number.isInteger(x)&&0<=x&&x<size);
    }
    if(!permutation(siteMap,13)||!permutation(colorMap,current.palette))throw Error("not two bijections");
    for(let a=0;a<13;a++)for(let b=a+1;b<13;b++){
      if(colorMap[root.site[a][b]]!==current.site[siteMap[a]][siteMap[b]])throw Error("incorrect represented edge");
      comparedEdges++;
    }
    observed[Number(orbit)]++;
  }
  if(representatives.some((r,i)=>r.size!==observed[i]))throw Error("wrong class sizes");
  // A colour-preserving site isomorphism preserves the degrees in each
  // colour. Arbitrary renaming of colours permutes these degree profiles.
  let comparedClasses = 0;
  for (let a = 0; a < graphs.length; a++) {
    for (let b = 0; b < a; b++) {
      if (graphs[a].fingerprint === graphs[b].fingerprint) {
        throw Error("An invariant failed to separate representatives " + a + " and " + b);
      }
      comparedClasses++;
    }
  }
  return {input_words:words.length,classes:graphs.length,certified_bijections:certificate.length,
    checked_edge_images:comparedEdges,classes_by_rare_count:rareDistribution,
    largest_class:Math.max(...observed),distinctness_audit:{representative_pairs:comparedClasses,different_colour_degree_profiles:comparedClasses},failures:0};
}

const root = new URL('../receipts/thirteen-word-orbits/', import.meta.url);
const read = name => readFileSync(new URL(name, root), 'utf8');
const certificates = Array.from({length: 5}, (_, i) => read('maps-' + i + '.tsv'));
console.log(JSON.stringify(verifyOrbitTables(inputTables(), read('representatives.tsv'), certificates), null, 2));
