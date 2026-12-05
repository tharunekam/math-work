import {readFileSync, writeFileSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {cases,testFamilies} from './check.mjs';
// Verify all finite refutations without trusting the optimizer's row bounds.
function replay(words,n,minimumScore,tapes) {
  if(words.length!==tapes.length)throw Error('roster length');
  let leaves=0,splits=0,largest=0;
  const total=1<<n;
  const pop=new Uint8Array(total);for(let i=1;i<total;i++)pop[i]=pop[i>>1]+(i&1);
  const tags=new Int32Array(n*total),values=new Uint8Array(n*total);
  for(let r=0;r<words.length;r++){
    const word=words[r],tape=tapes[r],opposed=Array.from({length:n},()=>new Uint16Array(n));
    let p=0,E=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
      if(word[p++]!=='1')continue;E++;
      for(const [a,b,c] of [[i,j,k],[j,k,i],[k,i,j]]){opposed[a][b]|=1<<c;opposed[a][c]|=1<<b;}
    }
    // Branch the independence number on a maximum-degree vertex of the
    // induced link graph. An edgeless induced graph contributes all vertices.
    function alpha(i,s) {
      if(!s)return 0;const id=i*total+s;if(tags[id]===r+1)return values[id];
      let vertex=0,d=0;
      for(let u=s;u;u&=u-1){let j=31-Math.clz32(u&-u),h=pop[opposed[i][j]&s];if(h>d){d=h;vertex=j;}}
      const left=s&~(1<<vertex);
      const ans=d?Math.max(alpha(i,left),1+alpha(i,left&~opposed[i][vertex])):pop[s];
      tags[id]=r+1;values[id]=ans;return ans;
    }
    let pos=0;
    function walk(allow) {
      if(pos>=tape.length)throw Error('truncated tree');
      const token=tape[pos++];
      if(!Number.isSafeInteger(token)||token<0)throw Error('invalid token');
      if(token===0){
        const bound=allow.reduce((k,s,i)=>k+alpha(i,s),0);
        if(2*E+bound>=minimumScore)throw Error('invalid sum upper bound');
        leaves++;return;
      }
      const i=Math.floor((token-1)/n),j=(token-1)%n;
      if(i>=j||j>=n||!(allow[i]&(1<<j))||!(allow[j]&(1<<i)))throw Error('invalid split');
      splits++;
      const a=allow.slice();a[i]&=~(1<<j);walk(a);
      const b=allow.slice();b[j]&=~(1<<i);walk(b);
    }
    walk(Array.from({length:n},(_,i)=>(total-1)^(1<<i)));
    if(pos!==tape.length)throw Error('trailing tree');
    largest=Math.max(largest,tape.length);
  }
  return {families:words.length,splits,leaves,tokens:splits+leaves,largest};
}

const path=join(dirname(fileURLToPath(import.meta.url)),'certificates');
const generate=process.argv.includes('--generate');
const result=[];
for(const [words,n,score,edges,count] of cases){
  const file=join(path,`n${n}-e${edges}.json`);
  if(generate){
    const tapes=[];
    testFamilies(words,n,score,(i,tape)=>{
      if(i!==tapes.length)throw Error('unordered certificate');
      tapes.push(tape);
    });
    writeFileSync(file,JSON.stringify(tapes)+'\n');
  }
  const bytes=readFileSync(file),tapes=JSON.parse(bytes);
  if(words.length!==count)throw Error('row count');
  result.push({n,edges,target_arcs:score-2*edges,sha256:createHash('sha256').update(bytes).digest('hex'),
    ...replay(words,n,score,tapes)});
}
console.log(JSON.stringify(result));
