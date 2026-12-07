import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {tag} from './four-terminals/exceptional_seven_route.mjs';
function rank(cases,models){
const hist=new Map;for(let a=0;a<=7;a++)for(let b=0;b+a<=7;b++)for(let c=0;c+b+a<=7;c++) {const r=7-a-b-c;let count=1,tt=0;for(const f of [a,b,c,r]){for(let j=1;j<=f;j++)count*= (tt+j)/j;tt+=f;}hist.set([a,b,c,r].join(),Math.round(count)*2**r);}
const weights=[];function gcd(a,b){return b?gcd(b,a%b):a}for(let a=0;a<=8;a++)for(let b=0;b<=8;b++)for(let c=0;c<=8;c++)if(gcd(a,gcd(b,c))===1)weights.push([a,b,c]);
const reports=[];for(const item of cases){const seed=models.find(s=>s.id===item.root),base=tag(seed,item.rare),old=[0,0,0,0];base.forEach(c=>old[c]++);const rawHist=[];for(const [key,num] of hist){const h=key.split(',').map(Number);if(old[3]+h[3]>6||[0,1,2].reduce((s,k)=>s+Math.max(0,10-old[k]-h[k]),0)>8)continue;rawHist.push([h,num]);}const allowed=item.accepted.map(v=>{const h=[0,0,0,0];for(let i=0;i<7;i++){let c=Math.floor(v/5**i)%5;h[Math.min(c,3)]++;}return h;});const allowedHist={};for(const h of allowed){let key=h.join(',');allowedHist[key]=(allowedHist[key]??0)+1;}let best=null;
for(const w of weights){const level=Math.ceil((w.reduce((s,v,i)=>s+(10-old[i])*v,0)-Math.max(...w))/2);const high=h=>w[0]*h[0]+w[1]*h[1]+w[2]*h[2]>=level;let n=0;for(const [h,count] of rawHist)if(high(h))n+=count;const pos=Object.entries(allowedHist).reduce((s,[h,count])=>s+(high(h.split(',').map(Number))?count:0),0);const score=[pos,n,w.reduce((a,b)=>a+b,0)];if(!best||score[0]<best.score[0]||(score[0]===best.score[0]&&(score[1]<best.score[1]||score[1]===best.score[1]&&score[2]<best.score[2])))best={w,level,score};}reports.push({id:item.root,rare:item.rare,old,best});}return reports;
}
function partners(cases,weights,models) {
 const results=[];
 for(let n=0;n<cases.length;n++){
  const q=weights[n],rec=cases[n],base=tag(models.find(r=>r.id===q.id),q.rare),old=[0,0,0,0,0];
  for(const c of base)old[c]++;
  function counts(row){const hist=[0,0,0,0,0];for(let i=0;i<7;i++){hist[row%5]++;row=Math.floor(row/5);}return hist;}
  const hi=rec.accepted.filter(row=>counts(row).slice(0,3).reduce((s,c,i)=>s+c*q.best.w[i],0)>=q.best.level);
  const allowed=new Set(rec.accepted),entries=[];
  for(const x of hi){const left=counts(x),yy=[];let feasible=0,checked=0,alts=0;
   for(let y=0;y<78125;y++){const right=counts(y),occ=old.map((v,i)=>v+left[i]+right[i]),choices=[];
    for(let c=0;c<5;c++){const all=occ.slice();all[c]++;if(all[3]>0&&all[4]>0&&all.slice(0,3).every(t=>t>=10))choices.push(c);}
    if(choices.length){feasible++;if(allowed.has(y)){checked++;alts+=choices.length;yy.push([y,choices]);}}
   }entries.push({x,feasible,checked,alts,yy});
  }results.push({id:q.id,rare:q.rare,weight:q.best.w,level:q.best.level,rawHigh:q.best.score[1],hi,entries});
 }
 return results;
}
const [catalogue,universal,out]=process.argv.slice(2),sha=v=>createHash('sha256').update(v).digest('hex');
const data=fs.readFileSync(catalogue),replay=fs.readFileSync(universal);
if(sha(data)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e'||sha(replay)!=='847cb1ef9d9997d5b716bf545b1e3e3d466684508d49eacafd07b663f7cc6282')throw Error('input digest mismatch');
const models=data.toString().trim().split(/\r?\n/).map(l=>{let[id,tag,n,w]=l.split(' ');return {id:+id,tag,n:+n,w};});
const cases=JSON.parse(replay).unary_and_pair_counts;
const payload=JSON.stringify(partners(cases,rank(cases,models),models))+'\n';
if(sha(payload)!=='46d20a8d93c404be1e57c39c54369ee48513759d44491912bd52fcca9c834bd2')throw Error('weighted replay mismatch');
fs.writeFileSync(out,payload);console.log(sha(payload),out);
