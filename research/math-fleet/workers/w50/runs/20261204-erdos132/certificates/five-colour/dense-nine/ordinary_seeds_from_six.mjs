/** Exact maximum-core ternary seeds reconstructed exclusively from the six-site catalogue. */
import fs from 'node:fs';
import crypto from 'node:crypto';
import {fourColourSix} from './check_dense_nine.mjs';
const es=n=>Array.from({length:n},(_,i)=>Array.from({length:n-i-1},(_,j)=>[i,i+j+1])).flat();
function perms(xs){return !xs.length?[[]]:xs.flatMap((x,i)=>perms(xs.filter((_,j)=>j!==i)).map(p=>[x,...p]));}
const ids=n=>Array.from({length:n},(_,i)=>i);
const charts=Object.fromEntries([4,5,6,7].map(n=>[n,perms(ids(n))]));
function matrix(n,w){let g=ids(n).map(_=>Array(n).fill(-1));es(n).forEach(([i,j],k)=>g[i][j]=g[j][i]=+w[k]);return g;}
function normalized(g,p){
  const map=[];let top=0,word='';
  for(const [a,b] of es(p.length)){let x=g[p[a]][p[b]];if(map[x]===undefined)map[x]=top++;word+=map[x];}
  return {word,map};
}
function canonical(g,n){
  let best=null;for(const p of charts[n]){let d=normalized(g,p);
   if(best===null||d.word<best.word)best={word:d.word,p,map:d.map};}
  return best;
}
function deletionCharts(models){
 const five=new Map(models.filter(t=>t.n===5&&!t.w.includes('3')).map(t=>[canonical(matrix(5,t.w),5).word,t.id]));
 const out=[];
 for(const t of models.filter(t=>t.n===6)){let g=matrix(6,t.w);
  for(const drop of ids(6)){let kept=ids(6).filter(i=>i!==drop),d=normalized(g,kept);if(d.word.includes('3'))continue;
   let c=canonical(matrix(5,d.word),5),target=five.get(c.word);if(target===undefined)throw Error('missing deletion label');
   out.push({root:t.id,drop,kept,normalized:d,canonical:c,target});
  }
 }
 return out;
}
function fourCharts(models){
 const old=models.filter(t=>t.n===4&&!t.w.includes('3'));
 old.unshift({id:0,n:4,w:'000000'});
 const reps=new Map(old.map(t=>[canonical(matrix(4,t.w),4).word,t.id]));
 const all=[];
 for(let n=0;n<729;n++){const w=n.toString(3).padStart(6,'0'),c=canonical(matrix(4,w),4);
  if(!reps.has(c.word))throw Error('uncovered four-word');all.push({raw:w,canonical:c,target:reps.get(c.word)});}
 return all;
}
function rootedExtensions(models,allowed,n,expect){
 const start=models.filter(t=>t.n===n&&!t.w.includes('3'));const end=new Map(models.filter(t=>t.n===n+1&&!t.w.includes('3')).map(t=>[canonical(matrix(n+1,t.w),n+1).word,t.id]));
 const witnesses=[],positive=[];
 const slices=[];for(let m=0;m<(1<<n);m++){let p=ids(n).filter(i=>m>>i&1);if(p.length===5)slices.push([...p,n]);}
 for(const t of start){const g=matrix(n,t.w);g.forEach(row=>row.push(-1));g.push(Array(n+1).fill(-1));
  const outcomes=[];for(let code=0;code<3**n;code++){
   let d=code;for(let i=0;i<n;i++){g[i][n]=g[n][i]=d%3;d=Math.floor(d/3);}
   let obstruction=null;
   for(let j=0;j<slices.length;j++){const {word}=normalized(g,slices[j]);const key=parseInt(word,4);
    if(!allowed.has(key)){obstruction=[j,key];break;}}
   if(obstruction){outcomes.push(obstruction);continue;}
   const c=canonical(g,n+1),target=end.get(c.word);if(target===undefined)throw Error('unlabelled positive extension');
   positive.push({root:t.id,code,target,canonical:c});outcomes.push([-1,positive.length-1]);
  }
  witnesses.push({root:t.id,outcomes});
 }
 if(positive.length!==expect)throw Error('extension count changed');
 return {slices,witnesses,positive};
}
const [primary,dest]=process.argv.slice(2),raw=fs.readFileSync(primary),hash=x=>crypto.createHash('sha256').update(x).digest('hex');
if(hash(raw)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('catalogue mismatch');
const models=raw.toString().trim().split(/\r?\n/).map(l=>{const[id,flag,n,w]=l.split(' ');return{id:+id,flag,n:+n,w};}).filter(t=>t.flag==='K');
const allowed=fourColourSix(models.filter(t=>t.n===6)),four=fourCharts(models),five=deletionCharts(models);
if(new Set(four.map(x=>x.target)).size!==15||new Set(five.map(x=>x.target)).size!==21)throw Error('wrong ordinary seed sizes');
const seven=rootedExtensions(models,allowed,6,3),eight=rootedExtensions(models,allowed,7,0);
fs.mkdirSync(dest,{recursive:true});
for(const [name,data] of Object.entries({four,five,seven,eight})){const json=JSON.stringify(data)+'\n';fs.writeFileSync(dest+'/'+name+'.json',json);console.log(name,hash(json));}
