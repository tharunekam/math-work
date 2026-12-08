import {readFileSync} from 'node:fs';
function enumerateCore(phase, fixed, available, numberToChoose, nodeLimit) {
  const width = 307;
  const singletonBudget = 4;
  const residue = available.map(p => Array.from({length: width+1}, (_,x) => x%p));
  const initial = [], claims = fixed.map(() => []);
  for (let x=1;x<=width;x++) {
    const hits = fixed.map((p,i) => (phase+x)%p===0 ? i : -1).filter(i => i>=0);
    if (hits.length===0) initial.push(x);
    if (hits.length===1) claims[hits[0]].push(x);
  }
  let nodes=0, truncated=false;
  const answers=[];
  function search(open, needs, index, remaining, picks) {
    if (++nodes>nodeLimit) {truncated=true;return;}
    if (remaining===0) {
      if (open.length===singletonBudget) answers.push({chosen:picks.map(v=>v.slice()),singleton:open.slice()});
      if(open.length<singletonBudget) throw Error('a redundant large row would contradict the rank-43 upper bound');
      return;
    }
    if (available.length-index<remaining || open.length<2*remaining+singletonBudget) return;
    const maxima=[], supported=new Set();
    const reserved = new Set(needs.filter(row=>row.length===2).flat());
    let firstChoices=[];
    for (let k=index;k<available.length;k++) {
      const p=available[k], bins=new Uint8Array(p), forbidden=new Uint8Array(p), tab=residue[k];
      for(const x of reserved) forbidden[tab[x]]=1;
      for(const x of open) if(!forbidden[tab[x]]) bins[tab[x]]++;
      let best=0;
      for(let r=0;r<p;r++) if(bins[r]>=2) {
        best=Math.max(best,bins[r]);
        if(k===index) firstChoices.push([r,bins[r]]);
      }
      for(const x of open) if(bins[tab[x]]>=2)supported.add(x);
      maxima.push(best);
    }
    if(open.length-supported.size>singletonBudget)return;
    const first=maxima.shift();
    maxima.sort((a,b)=>b-a);
    const prior=singletonBudget+maxima.slice(0,remaining-1).reduce((a,b)=>a+b,0);
    let last=maxima[remaining-1]||0;
    if((remaining>1&&maxima[remaining-2]<2)||prior+Math.max(first,last)<open.length)return;
    const p=available[index],tab=residue[index];
    for(let j=firstChoices.length-1;j>=0;j--){
      const [r,count]=firstChoices[j];
      if(prior+count<open.length)continue;
      const survivingNeeds=needs.map(row=>row.filter(x=>tab[x]!==r));
      if(survivingNeeds.some(row=>row.length<2))continue;
      const own=open.filter(x=>tab[x]===r);
      search(open.filter(x=>tab[x]!==r),[...survivingNeeds,own],index+1,remaining-1,[...picks,[p,r]]);
      if(truncated)return;
    }
    if(p!==23&&p!==29&&last>=2&&prior+last>=open.length)search(open,needs,index+1,remaining,picks);
  }
  if(claims.every(row=>row.length>=2))search(initial,claims,0,numberToChoose,[]);
  return {phase,nodes,truncated,answers};
}

const certificate = JSON.parse(readFileSync(new URL('./unique-extremal-core.json',import.meta.url)));
const fixed = [3,5,7,11,13,17,19,23,29];
const available = [];
for (let p=31;p<307;p++) {
  let prime=true;
  for(let i=2;i*i<=p;i++) if(p%i===0)prime=false;
  if(prime)available.push(p);
}
const matches=[];
let nodes=0;
for(const phase of certificate.third.remaining){
  const result=enumerateCore(phase,fixed,available,30,Infinity);
  nodes+=result.nodes;
  for(const answer of result.answers) matches.push([phase,answer]);
}
if(JSON.stringify(matches)!==JSON.stringify(certificate.trueSolutions)) throw Error('extremal assignments differ');
console.log(certificate.third.remaining.length+' phases, '+nodes+' nodes, '+matches.length+' assignment');
