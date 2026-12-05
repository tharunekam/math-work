'use strict';
const fs=require('node:fs');
const zlib=require('node:zlib');
const crypto=require('node:crypto');
const n=11,all=(1<<n)-1;
const pc=new Uint8Array(all+1);
for(let s=1;s<=all;s++)pc[s]=pc[s&(s-1)]+1;
const first=s=>31-Math.clz32(s&-s);
function assert(p,msg){if(!p)throw new Error(msg);}
function family(word){
  const link=Array.from({length:n},()=>new Uint16Array(n));
  let jword=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++,jword++)if(word[jword]==='1'){
    link[i][j]|=1<<k;link[i][k]|=1<<j;
    link[j][i]|=1<<k;link[j][k]|=1<<i;
    link[k][i]|=1<<j;link[k][j]|=1<<i;
  }
  assert(jword===word.length,'edge bit count');
  return link;
}
function bestOrientations(link,target,accept){
  const alpha=[],sets=[];
  for(let i=0;i<n;i++){
    const opt=new Uint8Array(all+1),valid=new Uint8Array(all+1),out=[];
    valid[0]=1;out.push(0);
    for(let s=1;s<=all;s++)if(!(s&(1<<i))){
      const j=first(s),t=s^(1<<j);
      valid[s]=valid[t]&&!(link[i][j]&t)?1:0;
      opt[s]=Math.max(opt[t],1+opt[t&~link[i][j]]);
      if(valid[s])out.push(s);
    }
    out.sort((a,b)=>pc[b]-pc[a]||a-b);sets.push(out);alpha.push(opt);
  }
  let nodes=0,solutions=0;
  const out=new Uint16Array(n),av=Array.from({length:n},(_,i)=>all^(1<<i));
  function search(todo,score){
    nodes++;
    if(!todo){
      if(score===target){solutions++;accept(out);}
      return;
    }
    let upper=score,forced=0;
    for(let x=todo;x;x&=x-1){const i=first(x);upper+=alpha[i][av[i]];}
    if(upper<target)return;
    for(let x=todo;x;x&=x-1){
      const i=first(x);if(forced&(1<<i))continue;
      for(let y=x&(x-1)&~forced&av[i];y;y&=y-1){
        const j=first(y);if(!(av[j]&(1<<i)))continue;
        if(alpha[i][av[i]^(1<<j)]<alpha[i][av[i]]&&alpha[j][av[j]^(1<<i)]<alpha[j][av[j]]){
          forced|=(1<<i)|(1<<j);break;
        }
      }
    }
    if(upper-pc[forced]/2<target)return;
    let vertex=-1,choices=Infinity;
    for(let x=todo;x;x&=x-1){
      const i=first(x),floor=target-(upper-alpha[i][av[i]]);
      let count=0;
      for(const s of sets[i]){
        if(pc[s]<floor)break;
        if(!(s&~av[i]))count++;
        if(count>choices)break;
      }
      if(!count)return;
      if(count<choices){choices=count;vertex=i;}
    }
    const i=vertex,ib=1<<i,left=todo^ib;
    for(const s of sets[i]){
      if(upper-alpha[i][av[i]]+pc[s]<target)break;
      if(s&~av[i])continue;
      let changed=0;
      for(let x=left&s;x;x&=x-1){
        const j=first(x);
        if(av[j]&ib){av[j]^=ib;changed|=1<<j;}
      }
      out[i]=s;search(left,score+pc[s]);
      for(let x=changed;x;x&=x-1)av[first(x)]|=ib;
    }
  }
  search(all,0);
  return {nodes,solutions};
}

function automorphisms(link){
 const deg=link.map(row=>row.reduce((acc,x)=>acc+pc[x],0)/2);
 const sig=link.map((row,i)=>[deg[i],...[...row].map((v,j)=>16*deg[j]+pc[v]).sort((a,b)=>a-b)].join(','));
 const eligible=sig.map(a=>sig.reduce((mask,b,i)=>a===b?mask|(1<<i):mask,0));
 const pi=new Int8Array(n).fill(-1),group=[];
 function assign(left,used){
   if(!left){group.push(Array.from(pi));return;}
   let vertex=-1,choices=0,small=n+1;
   for(let x=left;x;x&=x-1){
     const i=first(x);let opts=eligible[i]&~used;
     for(let y=opts;y;y&=y-1){
       const j=first(y);
       for(let k=0;k<n;k++)if(pi[k]>=0){
         if(pc[link[i][k]]!==pc[link[j][pi[k]]]){opts&=~(1<<j);break;}
         for(let l=0;l<k;l++)if(pi[l]>=0&&((link[i][k]>>l)&1)!==((link[j][pi[k]]>>pi[l])&1)){opts&=~(1<<j);break;}
       }
     }
     if(!opts)return;
     if(pc[opts]<small){small=pc[opts];vertex=i;choices=opts;}
   }
   for(let y=choices;y;y&=y-1){const j=first(y);pi[vertex]=j;assign(left^(1<<vertex),used|(1<<j));pi[vertex]=-1;}
 }
 assign(all,0);
 return group;
}
function lexLess(x,y){
 for(let i=0;i<n;i++)if(x[i]!==y[i])return x[i]<y[i];
 return false;
}
function colexMask(link){
 let m=0n,index=0n;
 for(let k=2;k<n;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++,index++)
   if(link[i][j]>>k&1)m|=1n<<index;
 return String(m);
}
function renderFamily(word,id){
 const link=family(word),autos=automorphisms(link),seen=new Set(),orbits=[];
 const tables=autos.map(pi=>{
   const t=new Uint16Array(all+1);
   for(let s=1;s<=all;s++)t[s]=t[s&(s-1)]|(1<<pi[first(s)]);
   return t;
 });
 let counter=0;
 const search=bestOrientations(link,40,out=>{
   counter++;
   const original=out.join(',');
   if(seen.has(original))return;
   let canonical=Array.from(out),stab=0;
   const images=new Set();
   for(let a=0;a<autos.length;a++){
      const pi=autos[a],perm=tables[a],row=new Array(n);
      for(let i=0;i<n;i++)row[pi[i]]=perm[out[i]];
      const key=row.join(',');images.add(key);
      if(key===original)stab++;
      if(lexLess(row,canonical))canonical=row;
   }
   assert(stab*images.size===autos.length,'orbit-stabilizer');
   for(const key of images){assert(!seen.has(key),'duplicate orientation orbit');seen.add(key);}
   orbits.push({outgoing:canonical,stabilizer:stab,fixed_skeleton_orbit:images.size});
 });
 assert(counter===seen.size&&counter===search.solutions,'complete raw cover');
 orbits.sort((x,y)=>lexLess(x.outgoing,y.outgoing)?-1:lexLess(y.outgoing,x.outgoing)?1:0);
 return {source_index:id,ordinary_colex:colexMask(link),ordinary_stabilizer:autos.length,
         fixed_skeleton_solutions:counter,nodes:search.nodes,orbits};
}
const old=fs.readFileSync(process.argv[2]);
const originalGit=crypto.createHash('sha1').update('blob '+old.length+'\0').update(old).digest('hex');
assert(originalGit==='1be94bd44a2c213b441ecca0fce9752245056c2d','historical roster');
const roster=JSON.parse(zlib.gunzipSync(old));
assert(roster.s11e102.length===40,'extremal skeleton roster');
const result=roster.s11e102.map(renderFamily);
let raw=0,orbits=0,labelled=0,nn=0;
for(const g of result){
 raw+=g.fixed_skeleton_solutions;orbits+=g.orbits.length;nn+=g.nodes;
 const per=39916800*g.fixed_skeleton_solutions/g.ordinary_stabilizer;
 assert(Number.isSafeInteger(per)&&per===g.orbits.reduce((s,o)=>s+39916800/o.stabilizer,0),'full labelled count');
 labelled+=per;
}
const body={ordinary_roster:originalGit,order:n,ordinary_classes:40,maximum_accepted_ordered_triples:732,denominator:1331,
           fixed_representative_solutions:raw,isomorphism_classes:orbits,fully_labelled_templates:labelled,
           search_nodes:nn,families:result};
process.stdout.write(JSON.stringify(body,null,2)+'\n');
