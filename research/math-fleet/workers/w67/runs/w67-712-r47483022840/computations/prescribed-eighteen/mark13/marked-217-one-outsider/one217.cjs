'use strict';
const {system}=require('./restoration.cjs');
const pc=new Uint8Array(2048);for(let v=1;v<2048;v++)pc[v]=pc[v&(v-1)]+1;
function oneOutside(word,alternative=false,limit=Infinity){
 const old=system(12,word),q=old.points.length,T=140-q,counts={centres:0,doubleSets:0,spokes:0,calls:0,physical:0},flags=[];let open=false;
 for(let z=0;z<12;z++){
  counts.centres++;const v=Array.from({length:12},(_,i)=>i).filter(i=>i!==z),pair=[],idx=Array.from({length:11},()=>new Int8Array(11)),adj=v.map((u,i)=>v.reduce((a,b,j)=>a|old.bits[1<<z|1<<u|1<<b]<<j,0)),edge=new Uint8Array(2048),trip=[];
  for(let a=0;a<11;a++)for(let b=a+1;b<11;b++){idx[a][b]=idx[b][a]=pair.length;pair.push([a,b]);}
  for(let a=0;a<11;a++)for(let b=a+1;b<11;b++)for(let c=b+1;c<11;c++)if(old.bits[1<<v[a]|1<<v[b]|1<<v[c]])trip.push([idx[a][b],idx[a][c],idx[b][c]]);
  let alpha=0;for(let D=0;D<2048;D++){if(D){const b=31-Math.clz32(D&-D),r=D^(1<<b);edge[D]=edge[r]+pc[adj[b]&r];}if(!edge[D])alpha=Math.max(alpha,pc[D]);}
  if(alpha>T)throw Error('bound is not tight enough for this family');
  for(let D=0;D<2048;D++){
   if(pc[D]-edge[D]!==T)continue;counts.doubleSets++;const S=2047^D,least=S&-S,holes=new Uint8Array(55);
   for(const[i,[a,b]]of pair.entries())if((D>>a&1)&&(D>>b&1)&&(adj[a]>>b&1))holes[i]=1;
   const clauses=trip.filter(tr=>tr.every(i=>!holes[i]));
   for(let red=S;;red=(red-1)&S){
    if(!least||(red&least)){counts.spokes++;const sp=v.map((_,i)=>(D>>i&1)?3:(red>>i&1)?1:2),dom=new Uint8Array(55);
     for(const[i,[a,b]]of pair.entries())dom[i]=holes[i]?0:3^((adj[a]>>b&1)?sp[a]&sp[b]:0);
     if(pair.every((_,i)=>holes[i]||dom[i])){
      const freq=new Uint8Array(55);for(const cl of clauses)for(const i of cl)freq[i]++;
      function search(d){
       if(open)return;if(++counts.calls>limit){open=true;return;}
       let change=true;while(change){change=false;for(const cl of clauses){const [a,b,c]=cl;let forced=0;
        for(const[i,j,k]of[[a,b,c],[a,c,b],[b,c,a]])if(d[i]===d[j]&&d[i]!==3){const s=d[k]&(3^d[i]);if(!s)return;if(s!==d[k]){d[k]=s;change=true;}}}}
       let choice=-1;for(let i=0;i<55;i++)if(d[i]===3&&(choice<0||(!alternative&&freq[i]>freq[choice])||(alternative&&freq[i]<freq[choice])))choice=i;
       if(choice<0){counts.physical++;const colors=new Uint8Array(66);for(let i=0;i<11;i++)colors[old.index[1<<z|1<<v[i]]]=sp[i];for(const[i,[a,b]]of pair.entries())colors[old.index[1<<v[a]|1<<v[b]]]=d[i];
        flags.push([z,Array.from(colors).join('')]);return;}
       for(const val of (alternative?[2,1]:[1,2])){const t=d.slice();t[choice]=val;search(t);}
      }search(dom);
     }
    }
    if(!red||open)break;
   }
   if(open)break;
  }
  if(open)break;
 }
 flags.sort((a,b)=>a[0]-b[0]||a[1].localeCompare(b[1]));return{counts,flags,open};
}
module.exports={oneOutside};
