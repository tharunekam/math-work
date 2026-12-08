import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function gramPalette(n,w,pal){const d=Array.from({length:n},()=>Array(n).fill(0));let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){d[i][j]=d[j][i]=pal[Number(w[k++])];}
 const G=Array.from({length:n-1},(_,i)=>Array.from({length:n-1},(_,j)=>d[i+1][0]+d[j+1][0]-d[i+1][j+1]));
 let a=0,b=-1,s=0;for(let j=1;j<n-1;j++){s=G[a][a]*G[j][j]-G[a][j]*G[a][j];if(s<0)return false;if(s>0){b=j;break}}
 if(b<0){return G.every((row,i)=>row.every((v,j)=>v*G[a][a]===G[i][a]*G[a][j]))}
 for(let i=0;i<n-1;i++)for(let j=0;j<n-1;j++){if(G[i][j]*s!==G[i][a]*(G[b][b]*G[a][j]-G[a][b]*G[b][j])+G[i][b]*(G[a][a]*G[b][j]-G[a][b]*G[a][j]))return false}return true}

function perms(xs){if(!xs.length)return [[]];return xs.flatMap((x,i)=>perms(xs.filter((_,j)=>i!==j)).map(r=>[x,...r]))}

function witnessSuite(n,word,expected){
 const colors=Array.from({length:n},()=>Array(n).fill(-1));let x=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)colors[i][j]=colors[j][i]=Number(word[x++]);const pi=[1,3,4,7,9,12];function perm(x){return x.length?x.flatMap((v,i)=>perm(x.filter((_,j)=>i!==j)).map(r=>[v,...r])):[[]]}const all=perm(pi),valid=new Set(expected.map(p=>p.join(',')));const bad=new Set(all.flatMap((p,i)=>valid.has(p.join(','))?[]:[i]));const qs=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){const cs=[[a,b],[a,c],[a,d],[b,c],[b,d],[c,d]].map(([i,j])=>colors[i][j]);const failures=[];for(let i=0;i<all.length;i++){const [u,v,w,z,h,t]=cs.map(c=>all[i][c]);const A=2*u,B=2*v,C=2*w,E=u+v-z,F=u+w-h,G=v+w-t;const det=A*B*C+2*E*F*G-A*G*G-B*F*F-C*E*E;if(det)failures.push(i)}if(failures.length)qs.push({sites:[a,b,c,d],colors:cs,failures})}const picks=[];while(bad.size){let best=null,score=0;for(const q of qs){let ct=0;for(const i of q.failures)if(bad.has(i))ct++;if(ct>score){best=q;score=ct}}if(!score)throw Error('no Gram witness for '+bad.size);for(const j of best.failures){if(valid.has(all[j].join(',')))throw Error('selected true class');bad.delete(j)}picks.push({sites:best.sites,distance_labels:best.colors,excludes:score})}return picks}

const raw=readFileSync(process.argv[2]);
const digest=createHash('sha1').update(Buffer.from('blob '+raw.length+'\0')).update(raw).digest('hex');
if(digest!=='62de72515a5fee71d15c97d18b82cf06be9b14d4')throw Error('Wrong source table');
const src=raw.toString('utf8'), fixed=[1,3,4,7,9,12], permutations=perms(fixed), out=[];
for(const n of [12,13]){
  const words=[...src.match(new RegExp('def words'+n+' : List String := \\[([\\s\\S]*?)\\]'))[1].matchAll(/"([0-5]+)"/g)].map(x=>x[1]);
  for(const [index,word] of words.entries()){
    const allowed=[];
    for(const labels of permutations){
      if(!gramPalette(n,word,labels))continue;
      const counts=fixed.map(level=>[...word].filter(c=>labels[Number(c)]===level).length);
      allowed.push({labels,counts});
    }
    const witnesses=witnessSuite(n,word,allowed.map(a=>a.labels));
    out.push({n,index,word,witnesses,allowed});
  }
}
console.log(JSON.stringify({source_git_blob:digest,fixed,orders:[12,13],color_assignments_checked:out.length*720,witness_tuple_count:out.reduce((t,r)=>t+r.witnesses.length,0),rows:out},null,2));
