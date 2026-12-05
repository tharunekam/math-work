function findCover(tsv,positive){
const M=new Map(tsv.trim().split('\n').map(line=>{const [id,label,n,code]=line.trim().split(/\s+/);const g=Array.from({length:+n},()=>Array(+n).fill(-1));let ix=0;for(let i=0;i<+n;i++)for(let j=i+1;j<+n;j++)g[i][j]=g[j][i]=+code[ix++];return [+id,g]}));
function orders(n,k,sorted=false){let out=[];function rec(a){if(a.length===k){out.push(a);return}for(let i=sorted?(a.length?a[a.length-1]+1:0):0;i<n;i++)if(!a.includes(i))rec(a.concat(i))}rec([]);return out}
function canonSig(g,order){let s='',seen=[];for(let i=0;i<order.length;i++)for(let j=i+1;j<order.length;j++){const pc=g[order[i]][order[j]];let p=seen.indexOf(pc);if(p<0){p=seen.length;seen.push(pc)}s+=p}return [s,seen]}
const positiveRows=Object.entries(positive).flatMap(([a,b])=>b.map(c=>a+'/'+c));const incid=new Set(positiveRows);
const canonical=new Map();const perm=Object.fromEntries([3,4,5,6].map(k=>[k,orders(k,k)]));
function canon(g,v){const key=canonSig(g,v)[0];let saved=canonical.get(key);if(!saved){let min='9',best=[];for(const p of perm[v.length]){const t=canonSig(g,p.map(k=>v[k]))[0];if(t<min){min=t;best=p}}saved=[min,best];canonical.set(key,saved)}return [saved[0],saved[1].map(k=>v[k])];}
const targets=[5521,5522,5523,5524];let targetSigs={};for(const t of targets){for(const k of [3,4,5,6]){const codes=new Set();for(const v of orders(9,k,true))codes.add(canon(M.get(t),v)[0]);targetSigs[t+'-'+k]=codes;}}
const covers=new Map(),details=new Map(),minimum={3:0,4:0,5:0,6:0};let all=[];
for(let root=5359;root<=5469;root++){
 const G=M.get(root),patterns=[];
 for(const k of [3,4,5,6])for(const S of orders(6,k,true)){let [sig,order]=canon(G,S);const d=canonSig(G,order);if(d[0]!==sig)throw Error('palette mismatch');
 const used=d[1];const palette=used.concat([0,1,2,3].filter(x=>!used.includes(x)));
 let w=0n;for(const [i,v] of order.entries())w+=BigInt(v)<<(16n+4n*BigInt(i));for(const [i,v] of palette.entries())w+=BigInt(v)<<(52n+2n*BigInt(i));
 patterns.push({k,sig,word:w.toString()})}
 for(const target of targets){let options=[];for(const p of patterns){if(targetSigs[target+'-'+p.k].has(p.sig))continue;const cid=target+'-'+p.k+'-'+p.sig,caseKey=root+'/'+target;options.push(cid);if(!covers.has(cid))covers.set(cid,new Set());covers.get(cid).add(caseKey);
 if(!details.has(caseKey+'/'+cid))details.set(caseKey+'/'+cid,p);}
 const caseKey=root+'/'+target;if(incid.has(caseKey)!==(options.length===0))throw Error('bad exhaustive model incidence '+caseKey);if(options.length){all.push(caseKey);minimum[+options[0].split('-')[1]]++;}
 }}
 const rem=new Set(all),choice=[];
 while(rem.size){let best=null,bscore=-1,bcount=-1;for(const [key,v] of covers){const k=+key.split('-')[1];let n=0;for(const x of v)if(rem.has(x))n++;const score=n / ({3:1,4:2,5:4,6:7}[k]);if(score>bscore||(score===bscore&&n>bcount)){best=key;bscore=score;bcount=n}}if(!best||!bcount)throw Error('uncovered');const cases=[];for(const c of covers.get(best))if(rem.delete(c)){const [r,t]=c.split('/').map(Number);cases.push([r,t,details.get(c+'/'+best).word])}const [t,k,sig]=best.split('-');let small=0n;for(let i=0;i<sig.length;i++)small+=BigInt(+sig[i])<<(2n*BigInt(i));choice.push({target:+t,sites:+k,pattern:sig,small_code:small.toString(),cases})}
 return {source:'models.tsv',covered_pairs:all.length,positive_pairs:incid.size,smallest_sites:minimum,unique_possible_witness_patterns:covers.size,selected:choice};
}

function auditCover(tsv, plan) {
  const graphs = new Map(tsv.trim().split('\n').map(line => {
    const [id, , n, code] = line.trim().split(/\s+/);
    const g=Array.from({length:+n},()=>Array(+n).fill(-1));
    let k=0;
    for(let i=0;i<+n;i++)for(let j=i+1;j<+n;j++)g[i][j]=g[j][i]=+code[k++];
    return [+id,g];
  }));
  for(const p of plan.selected){
    const n=p.sites, target=graphs.get(p.target), pattern=Array.from({length:n},()=>Array(n).fill(-1));
    let k=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pattern[i][j]=pattern[j][i]=+p.pattern[k++];
    for(const [root, model, word] of p.cases){
      if(model!==p.target)throw Error('wrong target');
      const w=BigInt(word),sites=Array.from({length:n},(_,a)=>Number((w>>BigInt(16+4*a))%16n)%6);
      const colours=Array.from({length:4},(_,a)=>Number((w>>BigInt(52+2*a))%4n));
      if(new Set(sites).size!==n||new Set(colours).size!==4)throw Error('non-injective witness');
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
        if(colours[pattern[i][j]]!==graphs.get(root)[sites[i]][sites[j]])throw Error('wrong edge');
    }
    let states=0,attempts=0;
    function search(order,colours){
      states++;
      const i=order.length;
      if(i===n)return true;
      for(let v=0;v<9;v++){
        attempts++;
        if(order.includes(v))continue;
        const next=colours.slice();
        let good=true;
        for(let a=0;a<i;a++){
          const c=pattern[a][i],d=target[order[a]][v];
          if((next[c]!==-1&&next[c]!==d)||(next[c]===-1&&next.includes(d))){good=false;break;}
          next[c]=d;
        }
        if(good&&search(order.concat(v),next))return true;
      }
      return false;
    }
    if(search([],[-1,-1,-1,-1]))throw Error('the selected negative template has an embedding');
    p.search_states=states;p.tested_assignments=attempts;
  }
  return plan;
}

if (typeof process !== 'undefined' && process.argv[1]) {
  const fs = await import('node:fs/promises');
  const [modelsPath, positivePath, outputPath] = process.argv.slice(2);
  const tsv = await fs.readFile(modelsPath, 'utf8');
  const positive = JSON.parse(await fs.readFile(positivePath, 'utf8'));
  const result = auditCover(tsv, findCover(tsv, positive.targets_per_root));
  const {createHash} = await import('node:crypto');
  result.catalogue_sha256 = createHash('sha256').update(tsv).digest('hex');
  if (result.catalogue_sha256 !== positive.catalogue_sha256) throw Error('wrong catalogue');
  await fs.writeFile(outputPath, JSON.stringify(result, null, 2) + '\n');
}
