import {readFileSync} from 'node:fs';
import {verifiedBoards} from '../forbidden/independent.mjs';
import {verifyOldQuotas} from './replay.mjs';

function audit(steps){function affirm(v){if(!v)throw Error('invalid diagram witness');}let cycles=0,freshCount=0;for(let t=0;t<steps.length;t++){const S=steps[t],G=S.rows,u=S.pivot,adj=(i,j)=>Boolean(G[i]&1<<j),D=G.map((_,v)=>G.filter((_,i)=>adj(v,i)).length),old=[],seen=new Set;affirm(S.size===G.length&&S.deficiency===3-D[u]&&D[0]===2&&D[1]===2);
for(const [v,kind,a]of S.exclusions){affirm(v>=0&&v<G.length&&!seen.has(v)&&v!==u&&!adj(u,v));seen.add(v);
if(kind==='eligible')old.push(v);else if(kind==='cycle'){affirm([4,8,16].includes(a.length)&&a[0]===u&&a.at(-1)===v&&new Set(a).size===a.length&&a.every((x,i)=>x>=0&&x<G.length&&(!i||adj(a[i-1],x))));cycles++;}
else if(kind==='full mark')affirm(v<2&&D[v]===2&&a.length===2&&a[0]!==a[1]&&a.every(x=>adj(v,x)));else if(kind==='near mark')affirm(D[v]>=3&&a<2&&adj(v,a));else if(kind==='near high')affirm(D[v]>=3&&D[a]>=4&&adj(v,a));else throw Error('unknown exclusion');}
affirm(seen.size===G.length-D[u]-1);if(t+1<steps.length){affirm(!old.length);const out=G.slice();for(let j=0;j<S.deficiency;j++){out[u]|=1<<out.length;out.push(1<<u);freshCount++;}affirm(JSON.stringify(out)===JSON.stringify(steps[t+1].rows));}else affirm(old.length+21-G.length<S.deficiency);}
return {boards:steps.length,cycle_witnesses:cycles,forced_new_vertices:freshCount};}

const completed = new Set();
verifyOldQuotas([verifiedBoards[0]], graph => completed.add(graph.join(',')));
const hist = {}, minimal = [];
for (const key of completed) {
  const graph = key.split(',').map(Number);
  const deficit = graph.slice(13).reduce((s,row) => s + 3 - row.toString(2).replace(/0/g,'').length,0);
  hist[deficit] = (hist[deficit] || 0) + 1;
  if (deficit <= 2) minimal.push(key);
}
const certificate = JSON.parse(readFileSync(new URL('./five-board-witnesses.json',import.meta.url),'utf8'));
if (completed.size!==9186 || minimal.length!==1 || minimal[0]!==certificate[0].rows.join(',')) throw Error('original quota census changed');
console.log(JSON.stringify({partial_boards:completed.size,deficiency_histogram:hist,minimum:audit(certificate)},null,2));
