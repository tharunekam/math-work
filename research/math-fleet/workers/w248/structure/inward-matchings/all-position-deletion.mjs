function allDeletionRanks(n,show=false){
  const mod=x=>(x%n+n)%n,key=q=>q.reduce((a,x)=>a*n+x,0);
  const mat=[[1,0,0,1]],id=new Map([[key(mat[0]),0]]),dist=[0],adj=[],layers=[[0]];
  for(let v=0;v<mat.length;v++){
    const [a,b,c,d]=mat[v];
    const moves=[[b,mod(-a),d,mod(-c)],[mod(-b),a,mod(-d),c],[a,mod(a+b),c,mod(c+d)],[a,mod(b-a),c,mod(d-c)]];
    adj[v]=moves.map(q=>{const k=key(q);if(!id.has(k)){let h=dist[v]+1,i=mat.length;id.set(k,i);mat.push(q);dist.push(h);(layers[h]??=[]).push(i);}return id.get(k);});
  }
  const peak=layers.findIndex(a=>a.length===Math.max(...layers.map(x=>x.length)));
  const parents=new Array(mat.length);parents[0]=[];const obs=[];
  for(let d=1;d<layers.length;d++){
    for(let x of layers[d]){
      let ys=new Set;
      for(let j=0;j<4;j++){const u=adj[x][j^1];if(dist[u]!==d-1)continue;
        ys.add(u);for(let z of parents[u]){const y=adj[z][j];if(dist[y]===d-1)ys.add(y);}
      }
      parents[x]=[...ys];if(!ys.size)throw Error('nonidentity must have a predecessor');
    }
    let A=layers[d],B=layers[d-1],next=parents;
    if(A.length>B.length){A=layers[d-1];B=layers[d];next=new Array(mat.length);for(let i of A)next[i]=[];for(let x of B)for(let u of parents[x])next[u].push(x);}
    let mate=new Int32Array(mat.length).fill(-1),label=new Int32Array(mat.length);
    let matched=0;
    for(;;){let q=[],done=false;for(let u of A){label[u]=mate[u]<0?0:-1;if(mate[u]<0)q.push(u);}
      for(let t=0;t<q.length;t++){let u=q[t];for(let v of next[u]){let w=mate[v];if(w<0)done=true;else if(label[w]<0){label[w]=label[u]+1;q.push(w);}}}
      if(!done)break;
      function push(u){for(let v of next[u]){let w=mate[v];if(w<0||(label[w]===label[u]+1&&push(w))){mate[u]=v;mate[v]=u;return true;}}label[u]=-1;return false;}
      let prev=matched;for(let u of A)if(mate[u]<0&&push(u))matched++;if(matched===prev)throw Error('augmenting path failure');
    }
    let entry={n,d:d-1,lower:layers[d-1].length,upper:layers[d].length,matched,edges:layers[d].reduce((v,i)=>v+parents[i].length,0),postpeak:d-1>=peak};
    if(show&&matched<A.length){
      let pick=null;
      for(let root of A)if(mate[root]<0){let x=[root],xx=new Set(x),yy=new Set;for(let t=0;t<x.length;t++)for(let y of next[x[t]])if(!yy.has(y)){yy.add(y);let w=mate[y];if(w<0)throw Error('missed augmenting path');if(!xx.has(w)){xx.add(w);x.push(w);}}
        if(!pick||x.length<pick.x.length)pick={x,y:[...yy]};}
      const Y=pick.y,tab=new Map(Y.map((v,i)=>[v,i]));entry.witness={side:A===layers[d]?'upper':'lower',upper_or_source:pick.x.map(i=>mat[i]),neighbors:Y.map(i=>mat[i]),incidence:pick.x.map(i=>next[i].map(v=>tab.get(v)))};
    }
    obs.push(entry);
    if(d>1)for(let v of layers[d-2])parents[v]=undefined;
  }
  return obs;
}

function subwordSuperwords(n,target){
  const mod=x=>(x%n+n)%n,key=q=>q.reduce((a,x)=>a*n+x,0);
  const mat=[[1,0,0,1]],id=new Map([[key(mat[0]),0]]),dist=[0],adj=[],layers=[[0]];
  for(let v=0;v<mat.length;v++){
    const [a,b,c,d]=mat[v];
    const moves=[[b,mod(-a),d,mod(-c)],[mod(-b),a,mod(-d),c],[a,mod(a+b),c,mod(c+d)],[a,mod(b-a),c,mod(d-c)]];
    adj[v]=moves.map(q=>{const k=key(q);if(!id.has(k)){let h=dist[v]+1,i=mat.length;id.set(k,i);mat.push(q);dist.push(h);(layers[h]??=[]).push(i);}return id.get(k);});
  }
  const end=id.get(key(target)),k=dist[end],toEnd=new Int16Array(mat.length).fill(-1),q=[end];toEnd[end]=0;
  for(let i=0;i<q.length;i++){let x=q[i];for(let y of adj[x])if(toEnd[y]<0){toEnd[y]=toEnd[x]+1;q.push(y);}}
  const interval=q.filter(v=>dist[v]+toEnd[v]===k).sort((a,b)=>dist[a]-dist[b]),tag=new Map(interval.map((v,i)=>[v,i]));
  let nbrs=interval.map(u=>adj[u].map(v=>dist[v]===dist[u]+1&&tag.has(v)?tag.get(v):-1));
  let masks=Array(mat.length).fill(0n);masks[0]=1n<<BigInt(tag.get(0));
  const permMasks=Array.from({length:4},(_,j)=>nbrs.map(row=>row[j]<0?0n:1n<<BigInt(row[j])));
  let transfer=Array.from({length:4},()=>new Map());
  function update(mask,j){let z=transfer[j].get(mask);if(z!==undefined)return z;z=mask;for(let a=0;a<interval.length;a++)if((mask&(1n<<BigInt(a)))!==0n)z|=permMasks[j][a];transfer[j].set(mask,z);return z;}
  for(let i=0;i<layers.length-1;i++)for(let u of layers[i])for(let j=0;j<4;j++){let v=adj[u][j];if(dist[v]===i+1)masks[v]|=update(masks[u],j);}
  const bit=1n<<BigInt(tag.get(end)),atlas=layers.map(layer=>layer.filter(v=>(masks[v]&bit)!==0n));
  function spelling(v,p){
    if(v===0){if(p!==tag.get(0))throw Error('bad root');return [[],[]];}
    for(let j=0;j<4;j++){let a=adj[v][j^1];if(dist[a]!==dist[v]-1)continue;
      if((masks[a]&(1n<<BigInt(p)))!==0n){let [w,I]=spelling(a,p);w.push(j);return [w,I];}
      for(let i=0;i<nbrs.length;i++)if(nbrs[i][j]===p&&(masks[a]&(1n<<BigInt(i)))!==0n){let [w,I]=spelling(a,i);I.push(w.length);w.push(j);return [w,I];}
    }throw Error('no path');
  }
  let first=atlas.find((a,i)=>i>k+1&&a.length),example=first?spelling(first[0],tag.get(end)):null;
  return {example,n,target,k,interval:interval.length,counts:atlas.map(a=>a.length),examples:atlas.map(a=>a.length>0?mat[a[0]]:null)};
}
import {readFileSync} from 'node:fs';
import {deepStrictEqual as eq} from 'node:assert';
const census=readFileSync(new URL('./all-position-ranks.csv',import.meta.url),'utf8').trim().split('\n').slice(1);
const witnesses=JSON.parse(readFileSync(new URL('./all-position-witnesses.json',import.meta.url),'utf8'));
const selected=new Set(witnesses.ranks.map(x=>x.n));
let i=0;
for(let n=2;n<=64;n++){
  const ranks=allDeletionRanks(n,selected.has(n));
  for(const x of ranks){
    eq([x.n,x.d,x.lower,x.upper,x.matched,x.edges,Number(x.postpeak)].join(','),census[i++]);
    if(selected.has(n)&&x.witness)eq(x,witnesses.ranks.find(z=>z.n===n&&z.d===x.d));
  }
}
eq(i,census.length);
eq(subwordSuperwords(22,[11,8,15,11]),witnesses.subsequence);
console.log(i+' adjacent signed-sphere comparisons verified.');
