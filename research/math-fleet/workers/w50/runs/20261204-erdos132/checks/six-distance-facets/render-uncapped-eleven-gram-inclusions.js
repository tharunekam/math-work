'use strict';
const fs=require('node:fs'),path=require('node:path');
function embeddings(bank,hits){
 const edge=(n,i,j)=>i<j?i*(2*n-i-1)/2+j-i-1:j*(2*n-j-1)/2+i-j-1;
 const pack=(word,radix)=>[...word].reduceRight((t,x)=>BigInt(x)+BigInt(radix)*t,0n).toString();
 const records=[];
 for(const [r,stars,joins,[id,sites]] of hits){
  const n=7+stars.length,old=bank.seven[r].word,inner=bank.auxiliary_obstructions[id],word=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)word.push(j<7?+old[edge(7,i,j)]:i<7?Math.floor(stars[j-7]/5**i)%5:+joins[edge(stars.length,i-7,j-7)]);
  const k=1+Math.max(...[...inner].map(Number)),colors=Array(k).fill(-1);
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
   const c=+inner[edge(6,i,j)],h=word[edge(n,sites[i],sites[j])];
   if(colors[c]!==-1&&colors[c]!==h)throw Error('inconsistent inherited hue map');colors[c]=h;
  }
  if(colors.includes(-1)||new Set(colors).size!==k||new Set(sites).size!==6||sites.some(i=>i<0||i>=n))throw Error('noninjective signed inclusion');
  records.push([n,k,pack(word,8),pack(inner,8),pack(sites,16),pack(colors,16)]);
 }
 return records;
}
function render(records,width=32){
 const groups=[];for(let start=0;start<records.length;start+=width){
  const rows=records.slice(start,start+width),name='UncappedGramMap'+String(start).padStart(4,'0');
  const lines=['import UncappedGramInclusions','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace Erdos132.UncappedGramInclusions.Records',
   'def group'+start+' : List Inclusion := ['+rows.map(x=>'⟨'+x.join(',')+'⟩').join(',')+']',
   'theorem verified'+start+' : group'+start+'.all Inclusion.valid=true := by decide','#print axioms Erdos132.UncappedGramInclusions.Records.verified'+start,'end Erdos132.UncappedGramInclusions.Records',''];
  groups.push([name,lines.join('\n')]);
 }return groups;
}
module.exports={embeddings,render};
if(require.main===module){
 const check=require('./check-eleven-sparse-seven-four-hue.js'),bank=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-anchor-word-banks.json'),'utf8'));
 const result=check(bank,true),rows=embeddings(bank,result.proof.obstructions);
 if(rows.length!==4174)throw Error('Changed signed witness incidence');
 const out=process.argv[2];fs.mkdirSync(out,{recursive:true});
 for(const [n,s]of render(rows))fs.writeFileSync(path.join(out,n+'.lean'),s);
}
