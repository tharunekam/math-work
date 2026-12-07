import fs from 'node:fs';
import {createHash} from 'node:crypto';

function singletonJoins(dataset) {
  const slots=(i,j)=>{if(i>j) [i,j]=[j,i];return j*(j-1)/2+i};
  const key=(tag,S,E)=>tag+"|"+S.join(",")+"|"+E.join("");
  const hz=(tag,S,E)=>{
    const out=[0,0,0,0,0,0];
    for(const c of tag)out[Number(c)]++;
    for(const z of S)for(let p=0;p<4;p++)out[Math.floor(z/5**p)%5]++;
    for(const c of E)out[c]++;
    return out;
  };
  const bases=new Map(), layers={}, counts={}, failures=[], examples={}, records=[];
  for(const [tag,arr] of Object.entries(dataset.cards["10"]))for(const [S,word] of arr){
    const E=[...word].map(Number);bases.set(key(tag,S,E),{tag,S,E,ext:new Map()});
  }
  let restrictions=0;
  for(const [tag,arr] of Object.entries(dataset.cards["11"]))for(const [sig,word] of arr){
    const E=[...word].map(Number);
    for(let omit=0;omit<sig.length;omit++){
      const keep=sig.map((s,i)=>i).filter(i=>i!==omit);
      const S=keep.map(i=>sig[i]),e=[];
      for(let j=1;j<keep.length;j++)for(let i=0;i<j;i++)e.push(E[slots(keep[i],keep[j])]);
      const base=bases.get(key(tag,S,e));if(!base)throw Error("ten-site restriction absent");
      const profile=[];
      for(let p=3;p>=0;p--)profile.push(Math.floor(sig[omit]/(5**p))%5);
      for(let i of keep)profile.push(E[slots(i,omit)]);
      base.ext.set(profile.join(""),profile);restrictions++;
    }
  }
  let pairs=0, identicalRuledOut=0,totalCandidates=0;
  for(const [id,b] of bases){
    const prof=[...b.ext.values()];
    layers[prof.length]=(layers[prof.length]||0)+1;
    const old=hz(b.tag,b.S,b.E);
    if(old.reduce((a,b)=>a+b)!==45)throw Error("common core must have 45 edges");
    for(let i=0;i<prof.length;i++)for(let j=i;j<prof.length;j++){
      totalCandidates++;
      if(i===j){identicalRuledOut++;continue;}
      const h=old.slice();h[5]=1;
      for(const c of prof[i])h[c]++;
      for(const c of prof[j])h[c]++;
      if(h.reduce((a,b)=>a+b)!==66)throw Error("missing edges");
      const s=h.slice().sort((a,b)=>a-b), num=s.filter(x=>x>0&&x<=12).length;
      counts[num]=(counts[num]||0)+1;pairs++;
      const k=s.join(",");if(!examples[k])examples[k]=0;examples[k]++;
      if(num<3)failures.push({id,profiles:[prof[i],prof[j]],s});
      records.push([id,prof[i].join(""),prof[j].join(""),s]);
    }
  }
  return {bases:bases.size,restrictions,extensionsPerCommonCore:layers,totalCandidates,identicalRuledOut,distinctPairs:pairs,rareCount:counts,spectra:examples,failures,records};
}

const bytes=fs.readFileSync(process.argv[2]);
const digest=createHash('sha256').update(bytes).digest('hex');
if(digest!=='12fce913b52779c5ce843586ebb4b8e3d138ce76efd13f6a37f35b9c83fe666c') throw Error('Unexpected five-face deck');
const {records,...out}=singletonJoins(JSON.parse(bytes));
console.log(JSON.stringify({input_sha256:digest,...out},null,2));
if(process.argv[3])fs.writeFileSync(process.argv[3],JSON.stringify(records)+'\n');
