import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const [models, universal] = process.argv.slice(2);
function read(path,digest) {
  const b=readFileSync(path);
  if(createHash('sha256').update(b).digest('hex')!==digest) throw Error('Unexpected input '+path);
  return b.toString('utf8');
}
function findExplicitForbidden(raw, terminals) {
  const rows=raw.trim().split(/\n/).map(s=>s.split(/\s+/));
  const lookup={};
  for(const [id,f,n,w] of rows) if (f==='F'&&+n<=6) (lookup[n]??=new Map).set(w,+id);
  function idx(a,b){if(a>b)[a,b]=[b,a];return (17-a)*a/2+b-a-1;}
  function assignments(m) {
    const out=[],slots=[];
    for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)slots.push([a,b]);
    function walk(p,used) {
      if(p.length===m){out.push([p,slots.map(([a,b])=>idx(p[a],p[b]))]);return;}
      for(let j=0;j<9;j++)if(!(used&1<<j))walk([...p,j],used|1<<j);
    }
    walk([],0);return out;
  }
  const hits=new Map(),counts={};let left=terminals.filter(t=>t.witness.kind==='missing-six');
  for(let n=4;n<=6;n++){
    const A=assignments(n);const next=[];
    for(const t of left){
      const w=[...t.word].map(Number);let witness;
      for(const [sites,slots] of A){
        let names=[-1,-1,-1,-1,-1],colours=[],s='';
        for(const i of slots){const c=w[i];if(names[c]<0){names[c]=colours.length;colours.push(c);}if(colours.length>4)break;s+=names[c];}
        if(s.length!==slots.length)continue;
        const id=lookup[n].get(s);
        if(id===undefined)continue;
        for(let c=0;c<5&&colours.length<4;c++)if(!colours.includes(c))colours.push(c);
        witness={kind:'forbidden-catalogue',sites,pattern:s,colours,id,n};break;
      }
      if(witness){hits.set(t.word,witness);counts[n]=(counts[n]||0)+1;} else next.push(t);
    }
    left=next;if(!left.length)break;
  }
  if(left.length)throw Error('No forbidden template found on '+left[0].word);
  return {counts,terminals:terminals.map(t=>({...t,witness:hits.get(t.word)??t.witness}))};
}
const modelsText=read(models,'896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e');
const complete=JSON.parse(read(universal,'847cb1ef9d9997d5b716bf545b1e3e3d466684508d49eacafd07b663f7cc6282'));
process.stdout.write(JSON.stringify(findExplicitForbidden(modelsText,complete.balanced_terminals),null,2)+'\n');
