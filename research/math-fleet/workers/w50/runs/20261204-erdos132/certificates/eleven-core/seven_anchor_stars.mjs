import fs from 'node:fs';
import { fileURLToPath } from 'node:url';

const rows = fs.readFileSync(fileURLToPath(new URL('../models.tsv',import.meta.url)), 'utf8').trim().split(/\r?\n/).map(line => line.trim().split(/\s+/));
const models = {}, roots = [];
for(const [raw,tag,n,word] of rows) if(tag === 'K') {
  (models[n] ??= []).push(word);
  if(Number(n)>=6) roots.push({id:Number(raw),n:Number(n),word});
}

function sevenAnchorStars(models, modelIndex){
  const seq=n=>Array.from({length:n},(_,i)=>i);
  function table(word){let n=(1+Math.sqrt(1+8*word.length))/2,M=seq(n).map(()=>[]),z=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)M[a][b]=M[b][a]=+word[z++];return M;}
  const S=table(models[9][modelIndex]), cases=[];
  for(let a=0;a<9;a++)for(let b=a+1;b<9;b++){
    let vs=seq(9).filter(i=>i!==a&&i!==b),old=[a,b].map(p=>vs.map(v=>S[v][p]).join('')),all=new Set;
    for(const w of models[8]){
      const t=table(w);
      function align(row,rename,taken){
        let next=row.length;
        if(next===7){
          const unused=seq(4).filter(c=>!rename.includes(c));if(unused.length>1)throw Error('Seven-root palette uses fewer than three labels');
          const x=seq(8).find(i=>!(taken>>i&1));all.add(row.map(i=>{let c=rename[t[i][x]];return c===-1?unused[0]:c;}).join(''));return;
        }
        for(let i=0;i<8;i++)if(!(taken>>i&1)){
          let names=rename.slice(),good=true;
          for(let j=0;j<next;j++){let c=t[i][row[j]],d=S[vs[next]][vs[j]];
            if(names[c]!==-1?names[c]!==d:names.includes(d)){good=false;break;}names[c]=d;
          }
          if(good)align([...row,i],names,taken|1<<i);
        }
      }
      align([],Array(4).fill(-1),0);
    }
    cases.push({omitted:[a,b],old,all:[...all].sort(),other:[...all].filter(s=>!old.includes(s))});
  }
  return {modelIndex,extensions:cases.reduce((n,c)=>n+c.all.length,0),newStars:cases.reduce((n,c)=>n+c.other.length,0),cases};
}
for(let i=0;i<4;i++) console.log(JSON.stringify(sevenAnchorStars(models,i)));
