import {mkdirSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {inputTables} from './thirteen-word-orbit-input.mjs';

function canonicalOrbit(input) {
  const n=13;
  const q=Math.max(...input)+1;
  const colors=Array.from({length:q},(_,i)=>i);
  const sites=Array.from({length:n},(_,i)=>i);
  const adjacency=sites.map(()=>new Int8Array(n).fill(-1));
  const degree=colors.map(()=>new Uint8Array(n));
  let slot=0;
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
    const c=input[slot++];adjacency[a][b]=adjacency[b][a]=c;
    degree[c][a]++;degree[c][b]++;
  }
  function signature(data){return String.fromCharCode(...data);}
  function buckets(vertices, classifier){
    const classes=new Map();
    for(const x of vertices){const key=classifier(x);if(!classes.has(key))classes.set(key,[]);classes.get(key).push(x);}
    return Array.from(classes.keys()).sort().map(key=>classes.get(key));
  }
  const colorClasses=buckets(colors,c=>signature(Array.from(degree[c]).sort((a,b)=>a-b)));
  function permutations(items){
    if(items.length<2)return [items];
    const all=[];
    for(let i=0;i<items.length;i++){
      const rest=items.filter((_,j)=>j!==i);
      for(const tail of permutations(rest))all.push([items[i],...tail]);
    }
    return all;
  }
  let assignments=[[]];
  for(const group of colorClasses){
    const orders=permutations(group);
    assignments=assignments.flatMap(prefix=>orders.map(order=>prefix.concat(order)));
  }
  let key=null, canonicalSites=null, canonicalColors=null, leaves=0;
  for(const orderedColors of assignments) {
    const indices=new Uint8Array(q);orderedColors.forEach((c,i)=>indices[c]=i);
    const rows=adjacency.map((row,v)=>Array.from(row,(c,w)=>c<0?-1:indices[c]));
    function refine(partition) {
      while(true){
        const subgroup=partition.flatMap(cell=>cell.length<2?[cell]:buckets(cell,v=>{
          const data=[];
          for(const other of partition){
            const counts=new Uint8Array(q);
            for(const w of other)if(v!==w)counts[rows[v][w]]++;
            data.push(...counts);
          }
          return signature(data);
        }));
        if(subgroup.length===partition.length)return subgroup;
        partition=subgroup;
      }
    }
    function search(partition) {
      const cells=refine(partition);
      const idx=cells.findIndex(cell=>cell.length>1);
      if(idx>=0){
        for(const v of cells[idx]){
          const rest=cells[idx].filter(w=>w!==v);
          search([...cells.slice(0,idx),[v],rest,...cells.slice(idx+1)]);
        }
        return;
      }
      leaves++;
      const flattened=cells.map(x=>x[0]);
      let result='';
      for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)result+=rows[flattened[a]][flattened[b]];
      if(key===null||result<key){key=result;canonicalSites=flattened;canonicalColors=Array.from(indices);}
    }
    search([sites]);
  }
  return {key,canonicalSites,canonicalColors,leaves,assignments:assignments.length};
}

function makeCertificates(words, canonicalRecords, representatives) {
  const alphabet="0123456789abc";
  const bijections=canonicalRecords.map((record,index)=>{
    const [orbit,sites,colors]=record;
    const first=representatives[orbit][1];
    const [,rootSites,rootColors]=canonicalRecords[first];
    let siteMap="",colorMap="";
    for(const oldSite of alphabet)siteMap+=sites[rootSites.indexOf(oldSite)];
    for(const color of rootColors)colorMap+=String(colors.indexOf(color));
    return [index,orbit,siteMap,colorMap].join("\t")+"\n";
  });
  const repTable="orbit\tfirst_word\tcount\trare\tword_base8_le\n"+
    representatives.map(([orbit,index,count,rare])=>[orbit,index,count,rare,words[index]].join("\t")+"\n").join("");
  const slices=[];
  for(let i=0;i<bijections.length;i+=2200)slices.push("word_index\torbit\tfrom_representative_sites\tfrom_representative_colours\n"+bijections.slice(i,i+2200).join(""));
  return {repTable,slices};
}

const outputDirectory = process.argv[2];
if (!outputDirectory) throw Error('Pass the output directory for the six TSV files');
const words = inputTables().flatMap(table => table.trimEnd().split(/\r?\n/).slice(1).map(line => line.split('\t')[3]));
const groups = new Map();
const records = [];
for (const [index, original] of words.entries()) {
  let word = BigInt(original);
  const digits = Array.from({length: 78}, () => {
    const digit = Number(word & 7n);
    word >>= 3n;
    return digit;
  });
  const row = canonicalOrbit(digits);
  if (!groups.has(row.key)) {
    const counts = Array(8).fill(0);
    for (const digit of digits) counts[digit]++;
    const rare = counts.filter(n => n > 0 && n <= 13).length;
    groups.set(row.key, [groups.size, index, 0, rare, row.key]);
  }
  const group = groups.get(row.key);
  group[2]++;
  records.push([group[0], row.canonicalSites.map(v => v.toString(16)).join(''), row.canonicalColors.join('')]);
}
const tables = makeCertificates(words, records, Array.from(groups.values()));
mkdirSync(outputDirectory, {recursive: true});
writeFileSync(join(outputDirectory, 'representatives.tsv'), tables.repTable);
tables.slices.forEach((source, i) => writeFileSync(join(outputDirectory, 'maps-' + i + '.tsv'), source));
