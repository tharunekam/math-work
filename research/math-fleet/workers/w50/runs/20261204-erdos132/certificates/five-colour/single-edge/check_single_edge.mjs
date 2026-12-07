import fs from 'node:fs';
import crypto from 'node:crypto';
function oneEdge(input,n){
 const k=n-1,models=input.split('\n').map(l=>l.split(' ')).filter(r=>r[1]=='K'&&+r[2]==k);
 let cards=[],ps=[];function pr(a,l){if(!l.length)ps.push(a);for(let x of l)pr([...a,x],l.filter(j=>j!==x))}pr([],[0,1,2,3]);for(const [id,flag,s,w] of models){let m=Array.from({length:k},()=>Array(k)),h=[0,0,0,0],p=0;for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){let c=+w[p++];h[c]++;m[i][j]=m[j][i]=c;}for(let x=0;x<k;x++){let deg=[0,0,0,0];for(let j=0;j<k;j++)if(x!==j)deg[m[x][j]]++;cards.push({id,x,deg,h,sub:h.map((a,i)=>a-deg[i])})}}
 let pairs=0,three=0,survs=[],seen=new Set,profiles=new Set;
 for(const a of cards)for(const b of cards)for(const p of ps){if(!b.sub.every((v,i)=>a.sub[p[i]]===v))continue;pairs++;let h=[...a.h];for(let i=0;i<4;i++)h[p[i]]+=b.deg[i];if(h.filter(x=>x>n).length>=3){three++;profiles.add(h.sort((a,b)=>a-b).toString());survs.push([a.id,a.x,b.id,b.x,p.join('')]);}}
 return {n,models:models.length,cards:cards.length,pairs,three,profiles:[...profiles],examples:survs.slice(0,7)};
}
function regularTwin(word,n){const m=Array.from({length:n},()=>Array(n).fill(-1));let pos=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)m[i][j]=m[j][i]=+word[pos++];const deg=m.map(row=>[0,1,2,3].map(c=>row.filter(d=>d===c).length)),out=[];for(let a=0;a<n;a++){let found=null;for(let s=0;s<n&&!found;s++){if(s===a)continue;let fixes=[];for(let x=0;x<n;x++)if(x!==a&&x!==s&&m[x][s]===m[x][a])fixes.push(x);if(fixes.length>=2)found=[s,fixes[0],fixes[1]];}out.push(found);}return{degrees:deg,collisionWrtTwin:out};}
const buffer=fs.readFileSync(process.argv[2]);
if(crypto.createHash('sha256').update(buffer).digest('hex')!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e') throw new Error('catalogue checksum');
const text=buffer.toString().trim().split(/\r?\n/).map(line=>line.trim().split(/\s+/).join(' ')).join('\n');
for(const n of [9,10]){
  const result=oneEdge(text,n);
  if(result.pairs!==(n===9?2445:2065)||result.three!==(n===9?384:1944))throw new Error('unexpected deletion orbit counts');
  console.log(JSON.stringify(result));
}
