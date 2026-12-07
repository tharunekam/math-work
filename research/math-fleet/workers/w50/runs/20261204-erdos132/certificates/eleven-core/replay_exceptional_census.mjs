import {readFileSync,readdirSync} from 'node:fs';
import {join,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';

function exhaustive(modelsText, diagrams, definitions, local) {
  const ok=(condition,msg)=>{if(!condition)throw Error(msg);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const rows=new Map(modelsText.trim().split('\n').map(r=>{
    const [i,kind,order,word]=r.trim().split(/\s+/);return [+i,{kind,n:+order,d:Array.from(word,Number)}];}));
  const roots=[...new Set(diagrams.leaves.map(r=>r.root))].sort((a,b)=>a-b);
  const modulus=1000003;
  const cube=x=>(((x*x)%modulus)*x)%modulus;
  const score=(n,table)=>{
    const v=Array(n).fill(0);
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const p=8**table[i*n+j];v[i]+=p;v[j]+=p;}
    let a=0,b=0;
    for(let i=0;i<n;i++){a+=cube(v[i]);for(let j=i+1;j<n;j++){
      const x=v[i],y=v[j],c=table[i*n+j];
      const val=((x+y+1)**2+(c+1)*(x*y+1))%modulus;
      b+=2*cube(val);
    }}
    return (a%modulus)*modulus+(b%modulus);
  };
  const fill=(n,d,p=[0,1,2,3])=>{
    const g=new Uint8Array(n*n);let k=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)g[i*n+j]=g[j*n+i]=p[d[k++]];
    return g;};
  const perms=list=>list.length?list.flatMap(v=>perms(list.filter(k=>k!==v)).map(t=>[v,...t])):[[]];
  const palette=perms([0,1,2,3]);
  const scores={6:new Set(),7:new Set()};
  for(const r of roots){const {n,d}=rows.get(r);for(const p of palette)scores[n].add(score(n,fill(n,d,p)));}
  for(const n of [6,7]){
    const ref=JSON.parse(definitions.match(new RegExp('def scores'+n+' : List Nat := (\\[[^\\]]*\\])'))[1]);
    ok(eq([...scores[n]].sort((a,b)=>a-b),ref),'canonical score roster differs at '+n);
  }
  const single=new Set(),badPair=new Set(),expectedTriple=new Set();
  const sk=(r,a)=>r+'/'+a;
  const pk=(r,a,b,l)=>[r,...[a,b].sort(),l].join('/');
  const tk=(r,stars,l)=>{
    const k=[0,1,2].sort((a,b)=>stars[a].localeCompare(stars[b]));
    const edge=(a,b)=>l[Math.min(a,b)===1?2:Math.max(a,b)-1];
    return [r,...k.map(i=>stars[i]),edge(k[0],k[1]),edge(k[0],k[2]),edge(k[1],k[2])].join('/');
  };
  for(const r of diagrams.leaves){
    if(r.stars.length===1){const k=sk(r.root,r.stars[0]);ok(!single.has(k),'duplicate singleton');single.add(k);}
    else {const k=pk(r.root,...r.stars,r.link[0]);ok(!badPair.has(k),'duplicate pair');badPair.add(k);}
  }
  for(const r of diagrams.triple)expectedTriple.add(tk(r.root,r.stars,r.links));
  const actualTriple=new Set(),allSingle=new Set(),allBadPair=new Set();
  let tested=0,hits=0,pairs=0,legalPairs=0,triples=0,labelled=0;
  const byRoot={};
  for(const r of roots){
    const {n,d}=rows.get(r),g=fill(n,d),limit=4**(n-1);
    const stated=definitions.split('def accepted'+r+' : Nat → List Nat\n')[1].split('\n\n')[0];
    const accepts=new Map([...stated.matchAll(/\| (\d+) => (\[[^\]]*\])/g)].map(m=>[+m[1],JSON.parse(m[2])]));
    const left=new Set();let at=0,removed=0;
    for(let m=0;m<n;m++){
      const found=[];
      for(let code=0;code<limit;code++){
        let q=code;const star=Array(n);
        for(let i=0;i<n;i++){if(i===m){star[i]=4;continue;}star[i]=q%4;q=Math.floor(q/4);g[m*n+i]=g[i*n+m]=star[i];}
        tested++;
        if(scores[n].has(score(n,g))){
          found.push(code);hits++;at++;
          const key=sk(r,star.join(''));
          if(single.has(key)){removed++;allSingle.add(key);}else left.add(star.join(''));
        }
      }
      ok(eq(found,accepts.get(m)||[]),'replacement enumeration differs at '+r+'/'+m);
      g.set(fill(n,d));
    }
    const file=local['ExceptionalSinglePool'+r]||'';
    const poolEntry=file.match(/def pool\d+ : List Nat := (\[[^\]]*\])/);
    const pool=(poolEntry?JSON.parse(poolEntry[1]):[]).map(v=>Array.from({length:n},(_,i)=>Math.floor(v/8**i)%8).join(''));
    ok(eq([...left].sort(),[...pool].sort()),'single pool differs at '+r);
    const count=pool.length,endpoint=local['ExceptionalSix'+r]||'';
    byRoot[r]={size:n,replacements:n*limit,score_hits:at,obstructed_singletons:removed,retained_singletons:count};
    if(count<3)continue;
    const masks=JSON.parse(endpoint.match(/private def mask\d+ [\s\S]*?\n  (\[[^\]]*\])\.getD/)[1]);
    ok(masks.length===count*count,'bad matrix size');
    for(let i=0;i<count;i++)for(let j=i+1;j<count;j++)for(let l=0;l<5;l++){
      const key=pk(r,pool[i],pool[j],l);
      const allowed=Boolean(masks[i*count+j]&(1<<l));
      ok(allowed===!badPair.has(key),'pair mask differs at '+key);
      pairs++;if(allowed)legalPairs++;else allBadPair.add(key);
    }
    for(let i=0;i<count;i++)for(let j=i+1;j<count;j++)for(let k=j+1;k<count;k++){
      triples++;
      for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let c=0;c<5;c++){
        labelled++;
        if((masks[i*count+j]&(1<<a))&&(masks[i*count+k]&(1<<b))&&(masks[j*count+k]&(1<<c)))
          actualTriple.add(tk(r,[pool[i],pool[j],pool[k]],[a,b,c]));
      }
    }
  }
  ok(eq([...single].sort(),[...allSingle].sort()),'unused singleton');
  ok(eq([...expectedTriple].sort(),[...actualTriple].sort()),'incomplete terminal triple list');
  const unused=[...badPair].filter(k=>!allBadPair.has(k));
  return {roots:roots.length,permuted_root_scores:roots.length*24,distinct_scores_six:scores[6].size,
    distinct_scores_seven:scores[7].size,replacement_words_tested:tested,accepted_replacements:hits,
    blocked_singletons:single.size,retained_singletons:hits-single.size,pair_label_cases:pairs,
    admitted_pair_labels:legalPairs,blocked_pair_labels_used:allBadPair.size,pair_certificates_unused:unused,
    unordered_star_triples:triples,triple_label_assignments:labelled,compatible_triple_assignments:actualTriple.size,by_root:byRoot};
}

const base=dirname(fileURLToPath(import.meta.url));
const read=name=>readFileSync(join(base,name),'utf8');
const folder='exceptional-lean';
const local=Object.fromEntries(readdirSync(join(base,folder)).filter(n=>/^Exceptional(?:SinglePool|Six)\d+\.lean$/.test(n)).map(n=>[n.slice(0,-5),read(join(folder,n))]));
const output=exhaustive(read('../models.tsv'),JSON.parse(read('exceptional-leaves-without-circle-assumptions.json')),read(join(folder,'ExceptionalSignatureData.lean')),local);
process.stdout.write(JSON.stringify(output,null,2)+'\n');
