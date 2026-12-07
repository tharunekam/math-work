/** Exhaustive five-colour test for nine planar sites with three colours of frequency ten or greater.
 * The two remaining colours occupy at most six of the 36 pairs.
 * Required data: the existing four-colour models.tsv. The definite outcomes are checked combinatorially.
 */
import fs from 'node:fs';
import crypto from 'node:crypto';
import {pathToFileURL} from 'node:url';
function canonicalHoles(edges) {
 const n=9,adj=Array.from({length:n},()=>Array(n).fill(0));for(let [i,j] of edges)adj[i][j]=adj[j][i]=1;
 let labels=adj.map(a=>a.reduce((x,y)=>x+y,0));
 for(let round=0;round<n;round++){
  const sig=labels.map((c,i)=>`${c}/${labels.filter((_,j)=>adj[i][j]).sort((a,b)=>a-b).join(',')}`),distinct=[...new Set(sig)].sort();
  const next=sig.map(s=>distinct.indexOf(s)),stop=new Set(labels).size===distinct.length;labels=next;if(stop)break;
 }
 const groups=[];for(let i=0;i<n;i++)(groups[labels[i]]??=[]).push(i);
 let best=Number.MAX_SAFE_INTEGER,bestMap=null,order=[];function visit(k){if(k===groups.length){let code=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)code=2*code+adj[order[i]][order[j]];if(code<best){best=code;bestMap=[...order];}return;}
 const g=groups[k];if(g.every(i=>adj[i].every(v=>!v))){order.push(...g);visit(k+1);order.length-=g.length;return;}
 function rec(ix){if(ix===g.length){visit(k+1);return;}let seen=new Set;for(let t=ix;t<g.length;t++){let twin=adj[g[t]].join('');if(seen.has(twin))continue;seen.add(twin);[g[ix],g[t]]=[g[t],g[ix]];order.push(g[ix]);rec(ix+1);order.pop();[g[ix],g[t]]=[g[t],g[ix]];}}rec(0);
 }visit(0);return {canonical:best,map:bestMap};
}

function allHoleShapes(canonical){
 const layers=[[{edge:[],k:0}]];
 const pos=(i,j)=>i*(17-i)/2+j-i-1;for(let k=1;k<=6;k++){let seen=new Map;
  for(let g of layers[k-1]){let old=new Set(g.edge.map(e=>pos(...e)));for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){if(old.has(pos(i,j)))continue;let edge=[...g.edge,[i,j]],z=canonical(edge);if(!seen.has(z.canonical))seen.set(z.canonical,{edge,k,canonical:z.canonical});}}layers.push([...seen.values()].sort((a,b)=>a.canonical-b.canonical));}
 return layers;
}

export function fourColourSix(roots){
  const bank = new Set();
  function permutations(order, index, run) {
    if(index === order.length){run(order);return;}
    for(let i=index;i<order.length;i++){
      [order[index],order[i]] = [order[i],order[index]];
      permutations(order,index+1,run);
      [order[index],order[i]] = [order[i],order[index]];
    }
  }
  for(const item of roots){
    let p=0;const graph=Array.from({length:6},()=>new Uint8Array(6));
    for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)graph[i][j]=graph[j][i]=+item.w[p++];
    permutations([0,1,2,3,4,5],0,order=>{
      const names=[-1,-1,-1,-1];let size=0,key=0;
      for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
        const c=graph[order[i]][order[j]];
        if(names[c]<0)names[c]=size++;
        key=4*key+names[c];
      }
      bank.add(key);
    });
  }
  if(roots.length!==111 || bank.size!==47306)throw Error("six-site inventory differs");
  return bank;
}

export function denseNine(rawModels,graphs,first,last,allowed,limit=0,obstructionLog=null){
 const n=9;
 const perms=k=>{let ans=[],a=Array.from({length:k},(_,i)=>i);function f(i){if(i===k){ans.push([...a]);return;}for(let j=i;j<k;j++){[a[i],a[j]]=[a[j],a[i]];f(i+1);[a[i],a[j]]=[a[j],a[i]];}}f(0);return ans;},cs=perms(3);
 const pairs=(v)=>{let o=[];for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)o.push([v[i],v[j]]);return o;};const range=k=>Array.from({length:k},(_,i)=>i);
 const pos=(i,j)=>{if(j<i)[i,j]=[j,i];return (17-i)*i/2+j-i-1;};
 const row=[];for(let k=1;k<=7;k++){const rs=rawModels.filter(x=>x.n===k),seen=new Set();if(k<4){for(let i=0;i<3**(k*(k-1)/2);i++)seen.add(i);}else{const p=perms(k),l=pairs(range(k));for(let r of rs){let g=Array.from({length:k},()=>new Uint8Array(k));l.forEach(([i,j],v)=>g[j][i]=g[i][j]=+r.w[v]);for(let pi of p){let a=l.map(([i,j])=>g[pi[i]][pi[j]]);for(let cs0 of cs)seen.add(a.reduce((z,c)=>3*z+cs0[c],0));}}}
 const width=k*(k-1)/2;row[k]=[...seen].map(s=>{let a=new Uint8Array(width);for(let i=width-1;i>=0;i--){a[i]=s%3;s=Math.floor(s/3);}return a;});}
 let result=[];
 for(let ind=first;ind<last;ind++){let {edge:holes,k:holeCount}=graphs[ind],sgraph=holes.map(e=>e.join('-')).join(' ');const colour=new Int8Array(36).fill(-1);for(let h of holes)colour[pos(...h)]=-2;let mis=[];for(let m=1;m<512;m++){
 const independent=(x)=>holes.every(([a,b])=>!(x>>a&1)||!(x>>b&1));if(!independent(m))continue;if(range(n).some(i=>!(m>>i&1)&&independent(m|(1<<i))))continue;mis.push(range(n).filter(i=>m>>i&1));}
 const max=Math.max(...mis.map(s=>s.length));if(max>7){result.push({ind,holeCount,max,sgraph,reason:'eight-free',solutions:0});continue;}
 const claimed=new Set(),stages=[];while(mis.length){const score=S=>{let edges=pairs(S).map(e=>pos(...e)),over=edges.filter(e=>claimed.has(e)).length,fresh=edges.length-over;return stages.length?((fresh===0?1e5:0)+100*over-fresh):edges.length;};let best=mis.reduce((i,S,j)=>score(mis[i])>=score(S)?i:j,0);let [v]=mis.splice(best,1);const edges=pairs(v).map(e=>pos(...e)),prior=[],fresh=[],oldpos=[],newpos=[];edges.forEach((e,x)=>{if(claimed.has(e)){prior.push(e);oldpos.push(x)}else{fresh.push(e);newpos.push(x);claimed.add(e);}});let by=new Map;for(const w of row[v.length]){if(!stages.length){let used=0,ok=true;for(let c of w){if(c>used){ok=false;break;}if(c===used)used++;}if(!ok)continue;}let k0=0,k1=0;for(let ix of oldpos)k0=3*k0+w[ix];for(let ix of newpos)k1=3*k1+w[ix];let list=by.get(k0);if(!list)by.set(k0,list=new Set);list.add(k1);}
 for(let [k,s]of by)by.set(k,[...s]);stages.push({v,prior,fresh,by});}
 if(claimed.size+holeCount!==36)throw Error('incomplete pair cover');
 let visits=0,circles=0,count=0,examples=[],histograms={},stop=false;
 function noC(){for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let counts=0,twice=0;for(let x=0;x<n;x++)if(i!==x&&j!==x){let a=colour[pos(i,x)],b=colour[pos(j,x)];if(a<0||b<0)continue;let bit=1<<(3*a+b);if(twice&bit)return false;twice|=counts&bit;counts|=bit;}}return true;}


 const fillings=[];for(let m=1;m<(1<<holeCount);m++){if(m&1)continue;let f=new Int8Array(36).fill(-1);for(let j=0;j<holeCount;j++)f[pos(...holes[j])]=3+(m>>j&1);fillings.push(f);}if(!fillings.length){result.push({ind,holeCount,max,sgraph,solutions:0,reason:'two distinct rare labels required'});continue;}
 const slots=Array.from({length:36},(_,i)=>colour[i]===-2?0:-1);stages.forEach((s,l)=>s.fresh.forEach(e=>slots[e]=l+1));const at=Array.from({length:stages.length+1},()=>[]);
 for(let m=0;m<512;m++){let v=range(n).filter(i=>m>>i&1);if(v.length!==6)continue;let e=pairs(v).map(x=>pos(...x));at[Math.max(...e.map(z=>slots[z]))].push(e);}

 const fullVectors=max===4 ? [...allowed].map(code=>{let arr=new Uint8Array(15);for(let i=14;i>=0;i--){arr[i]=code%4;code=Math.floor(code/4);}return arr;}) : [];
 const projectionCache=new Map;
 function projected(mask){if(projectionCache.has(mask))return projectionCache.get(mask);let indices=[];for(let j=0;j<15;j++)if(mask>>j&1)indices.push(j);
   let data=new Set;for(let row of fullVectors){let names=0xfff,seen=0,key=0;for(let ix of indices){let c=row[ix],v=names>>>(3*c)&7;if(v===7){v=seen++;names=(names&~(7<<(3*c)))|(v<<(3*c));}key=4*key+v;}data.add(key);}projectionCache.set(mask,data);return data;}
 const partial=Array.from({length:stages.length+1},()=>[]);
 if(max===4) for(let m=0;m<512;m++){let v=range(n).filter(i=>m>>i&1);if(v.length!==6)continue;let e=pairs(v).map(x=>pos(...x));let marked=e.filter(i=>colour[i]===-2);if(!marked.length)continue;
   for(let d=1;d<=stages.length;d++){let mask=0,sites=[],fresh=false;for(let i=0;i<15;i++)if(slots[e[i]]<=d){mask|=1<<i;sites.push(e[i]);if(slots[e[i]]===d)fresh=true;}
     if(!fresh||sites.length<8||sites.length>=15)continue;partial[d].push({sites,marked,mask,allowed:projected(mask)});}}

 function keep(f,d){function col(i){return colour[i]>=0?colour[i]:f[i];}
   for(let t of partial[d]){let v=f[t.marked[0]];if(t.marked.some(e=>f[e]!==v))continue;let names=0x7fff,seen=0,key=0;for(let e of t.sites){let c=col(e),p=names>>>(3*c)&7;if(p===7){p=seen++;names=(names&~(7<<(3*c)))|(p<<(3*c));}key=4*key+p;}if(!t.allowed.has(key)){
      if(obstructionLog)obstructionLog(t.mask,key);
      return false;
    }}
  for(let e of at[d]){let names=0x7fff,used=0,code=0;for(let slot of e){let c=col(slot),orig=(names>>>(3*c))&7,old=orig;if(orig===7){old=used++;names=(names&~(7<<(3*c)))|(old<<(3*c));}code=4*code+old;if(used>4)break;}if(used<=4&&!allowed.has(code)){
      if(obstructionLog)obstructionLog(32767,code);
      return false;
    }}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let once=0,twice=0;for(let x=0;x<n;x++)if(i!==x&&j!==x){let a=col(pos(i,x)),b=col(pos(j,x));if(a<0||b<0)continue;let bit=1<<(5*a+b);if(twice&bit)return false;twice|=once&bit;once|=bit;}}
  return true;}
 function walk(d,h,left,possible){visits++;if(h.reduce((s,a)=>s+Math.max(0,10-a),0)>left)return;possible=possible.filter(f=>keep(f,d));if(!possible.length){circles++;return;}if(d===stages.length){count++;let key=[...h].sort((x,y)=>x-y).join();histograms[key]=(histograms[key]||0)+1;if(examples.length<3)examples.push([...colour].map((v,i)=>v===-2?possible[0][i]:v).join(''));if(limit&&count>=limit)stop=true;return;}
 let {prior,fresh,by}=stages[d],z=0;for(let e of prior)z=3*z+colour[e];let allowed=by.get(z);if(!allowed)return;for(let w of allowed){let v=w;for(let j=fresh.length-1;j>=0;j--){let c=v%3;v=Math.floor(v/3);colour[fresh[j]]=c;h[c]++;}walk(d+1,h,left-fresh.length,possible);for(let e of fresh){h[colour[e]]--;colour[e]=-1;}if(stop)break;}}
 walk(0,[0,0,0],36-holeCount,fillings);
 result.push({ind,holeCount,max,sgraph,stages:stages.length,visits,circles,solutions:count,examples,histograms,stopped:stop});
 }
 return {rowCounts:row.map(x=>x?.length??null),result};
}

function main(){
const [file,outFile,firstArg,lastArg]=process.argv.slice(2);
const raw=fs.readFileSync(file);
const primary=crypto.createHash('sha256').update(raw).digest('hex');
if(primary!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('primary digest mismatch');
const models=raw.toString().trim().split(/\r?\n/).map(line=>{let [id,flag,n,w]=line.split(/\s+/);return {id:+id,flag,n:+n,w};}).filter(x=>x.flag==='K');
const small=models.filter(m=>m.n>=4 && m.n<=7 && !m.w.includes('3'));
const six=fourColourSix(models.filter(m=>m.n===6));
const levels=allHoleShapes(canonicalHoles);
const counts=levels.map(a=>a.length);
if(counts.join()!=='1,1,2,5,11,25,63')throw Error('unexpected nine-site hole atlas');
const graphs=levels.slice(1).flat();
const first=firstArg ? Number(firstArg) : 0;
const last=lastArg ? Number(lastArg) : graphs.length;
if(!Number.isInteger(first)||!Number.isInteger(last)||first<0||last>graphs.length||first>=last)throw Error('invalid graph interval');
const data=denseNine(small,graphs,first,last,six,1);
const receipt={catalogue_sha256:primary,shape_counts:counts,first,last,six_site_types:111,six_site_normalized_words:six.size,
  three_colour_types_by_size:[4,5,6,7].map(n=>[n,small.filter(s=>s.n===n).length]),...data};
fs.writeFileSync(outFile,JSON.stringify(receipt,null,2)+'\n');
if(data.result.some(r=>r.solutions || r.stopped))process.exitCode=1;

}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href)main();
