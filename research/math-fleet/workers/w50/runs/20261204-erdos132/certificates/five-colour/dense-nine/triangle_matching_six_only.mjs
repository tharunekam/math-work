import fs from 'node:fs';
import crypto from 'node:crypto';
function smallBanks(retained,orders=[4,5,6,7]){
 const bank={};
 for(const n of orders){
   const edges=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)edges.push([a,b]);
   const idx=(a,b)=>edges.findIndex(([u,v])=>u===Math.min(a,b)&&v===Math.max(a,b));
   const perm=[];function visit(p){if(p.length===n){perm.push(edges.map(([a,b])=>idx(p[a],p[b])));return;}for(let a=0;a<n;a++)if(!p.includes(a))visit([...p,a]);}visit([]);
   const data=new Set;for(const v of retained.filter(v=>v.n===n))for(const p of perm){let word=0,labels=0x7fff,top=0;for(const e of p){const c=+v.w[e];let t=labels>>>(3*c)&7;if(t===7){t=top++;labels=labels&~(7<<(3*c))|t<<(3*c);}word=word*4+t;}data.add(word);}bank[n]=data;
 }
 return bank;
}
function triangleSpokes(template,trip,sign,bank,full=true){
 const g=new Int8Array(81).fill(-1);
 const edges=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)edges.push([i,j]);
 const base=[0,0,0];function set(i,j,c){g[9*i+j]=g[9*j+i]=c;}
 edges.forEach(([a,b],i)=>{const c=+template.w[i];base[c]++;set(a,b,c);});
 const other=[0,1,2,3].filter(i=>i!==trip);
 const anchors=[trip,trip,...other];
 const hues=Array.from({length:6},(_,i)=>3+(sign>>i&1));
 const blocks={};for(let n=5;n<=9;n++){
   blocks[n]=[];
   for(let m=(1<<(n-1));m<(1<<n);m++){
     const v=Array.from({length:n},(_,i)=>i).filter(i=>m>>i&1);if(!bank[v.length])continue;
     let a=[];for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)a.push(9*v[i]+v[j]);
     blocks[n].push([bank[v.length],a]);
   }
 }
 function good(n){
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let s=0,d=0;for(let p=0;p<n;p++)if(p!==i&&p!==j){const bit=1<<(5*g[9*i+p]+g[9*j+p]);if(d&bit)return false;d|=s&bit;s|=bit;}}
   for(const [allowed,es] of blocks[n]){let names=0x7fff,next=0,w=0;for(const e of es){let c=g[e],v=names>>>(3*c)&7;if(v===7){v=next++;if(next===5)break;names=names&~(7<<(3*c))|v<<(3*c);}w=4*w+v;}if(next<=4&&!allowed.has(w))return false;}
   return true;
 }
 const candidates=[];
 for(let k=0;k<5;k++){const group=[];for(let code=0;code<27;code++){let t=code;const w=[],h=[0,0,0];for(let s=0;s<4;s++){let c=hues[k];if(s!==anchors[k]){c=t%3;t=Math.floor(t/3);h[c]++;}set(s,4,c);w.push(c);}
   if(good(5))group.push({w,h,code});}candidates[k]=group;}
 function at(v,r){for(let j=0;j<4;j++)set(j,v,r.w[j]);}
 const compat={};let totalPairs=0;
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){let table=[];for(let a=0;a<candidates[i].length;a++){at(4,candidates[i][a]);const out=[];for(let b=0;b<candidates[j].length;b++){at(5,candidates[j][b]);let mask=0;const cc=i===0&&j===1?[hues[5]]:[0,1,2];for(const c of cc){set(4,5,c);if(good(6))mask|=1<<c;}out[b]=mask;if(mask)totalPairs++;}table[a]=out;}compat[5*i+j]=table;}
 const order=[];for(let pos=0;pos<5;pos++){
   let best=-1,score=Infinity;for(let i=0;i<5;i++)if(!order.includes(i)){
     let weight=candidates[i].length;for(const j of order){const tab=compat[5*Math.min(i,j)+Math.max(i,j)];let non=0;for(const r of tab)non+=r.filter(x=>x!==0).length;weight*=non/Math.max(1,candidates[i].length*candidates[j].length);}
     if(weight<score){score=weight;best=i;}}
   order.push(best);
 }
 const rows=[],h=[...base],accepted=Array(6).fill(0),examined=Array(6).fill(0);
 function grow(depth){if(depth===5)return;const role=order[depth],v=4+depth;
  for(let index=0;index<candidates[role].length;index++){
    const r=candidates[role][index],masks=[];for(let z=0;z<depth;z++){const old=order[z],word=rows[z],tab=compat[5*Math.min(old,role)+Math.max(old,role)];masks[z]=old<role?tab[word][index]:tab[index][word];}
    if(masks.some(m=>!m))continue;at(v,r);for(let j=0;j<3;j++)h[j]+=r.h[j];rows[depth]=index;
    function paint(k){if(h.some(x=>x>10))return;if(k===depth){examined[depth+1]++;if(!good(v+1))return;accepted[depth+1]++;grow(depth+1);return;}
      for(let c=0;c<5;c++)if(masks[k]>>c&1){set(4+k,v,c);if(c<3)h[c]++;paint(k+1);if(c<3)h[c]--;}
    }paint(0);for(let j=0;j<3;j++)h[j]-=r.h[j];
  }
 }
 if(full)grow(0);
 return {root:template.id,triangle_core_site:trip,rare_bits:sign,singletons:candidates.map(c=>c.length),totalPairs,order,examined,accepted};
}
function rootSymmetries(template){
 const n=template.n,positions=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)positions.push([i,j]);
 const index=(a,b)=>positions.findIndex(([i,j])=>i===Math.min(a,b)&&j===Math.max(a,b));
 const result=[];
 function visit(p){if(p.length<n){for(let i=0;i<n;i++)if(!p.includes(i))visit([...p,i]);return;}
  const rel=[-1,-1,-1],used=new Set;
  for(let i=0;i<positions.length;i++){const [a,b]=positions[i],src=+template.w[i],dst=+template.w[index(p[a],p[b])];
    if(rel[src]>=0){if(rel[src]!==dst)return;}
    else {if(used.has(dst))return;rel[src]=dst;used.add(dst);}}
  function rest(){let i=rel.indexOf(-1);if(i<0){for(const rare of [[3,4],[4,3]])result.push({p:[...p],col:[...rel,...rare]});return;}
   for(let c=0;c<3;c++)if(!used.has(c)){used.add(c);rel[i]=c;rest();rel[i]=-1;used.delete(c);}
  }rest();
 }
 visit([]);return result;
}
function spokeOrbits(template,group){
 const n=template.n,N=5**n,seen=new Uint8Array(N),orbits=[];
 for(let v=0;v<N;v++){if(seen[v])continue;let x=v;const w=[];for(let j=0;j<n;j++){w.push(x%5);x=Math.floor(x/5);}
   const transformed=new Map;
   group.forEach(({p,col},j)=>{let t=0;for(let i=0;i<n;i++)t+=col[w[i]]*5**p[i];
    if(!transformed.has(t))transformed.set(t,j);
   });
   if(Math.min(...transformed.keys())!==v)throw Error('incomplete permutation group');
   for(const i of transformed.keys()){if(seen[i])throw Error('overlapping orbits');seen[i]=1;}
   orbits.push({code:v,charts:[...transformed]});
 }
 return orbits;
}
function triangleRoleOrbits(template,symmetries){
 const all=[];for(let trip=0;trip<4;trip++)for(let sign=2;sign<64;sign+=2)all.push([trip,sign]);
 const seen=new Set,groups=[];
 for(const [t,s] of all){const id=64*t+s;if(seen.has(id))continue;const persons=[0,1,2,3].filter(a=>a!==t);let got=new Map;
  for(let z=0;z<symmetries.length;z++){const sym=symmetries[z],next=sym.p[t],other=[0,1,2,3].filter(a=>a!==next);
   for(let sw=0;sw<2;sw++){const slots=[sw,1-sw,...persons.map(a=>2+other.indexOf(sym.p[a])),5];
    let newSign=0;for(let i=0;i<6;i++)if(s>>i&1)newSign|=1<<slots[i];if(sym.col[3]===4)newSign^=63;
    if(newSign&1)continue;
    const dest=64*next+newSign;
    if(!got.has(dest))got.set(dest,{case_id:dest,automorphism:z,swap_triangle_pair:sw});
   }
  }
  if(Math.min(...got.keys())!==id)throw Error('incomplete symmetry group');
  for(const z of got.keys()){if(seen.has(z))throw Error('overlap');seen.add(z);}
  groups.push({root:template.id,trip:t,sign:s,images:[...got.values()]});
 }
 if(seen.size!==124)throw Error('lost a case');return groups;
}
const [file,out]=process.argv.slice(2),raw=fs.readFileSync(file),sha=x=>crypto.createHash('sha256').update(x).digest('hex');
if(sha(raw)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('catalogue mismatch');
const r=raw.toString().trim().split(/\r?\n/).map(l=>{let[id,flag,n,w]=l.split(' ');return{id:+id,flag,n:+n,w}}).filter(q=>q.flag==='K');
const banks=smallBanks(r,[6]),cases=[],classes=[];
for(const template of [{id:0,n:4,w:'000000'},...r.filter(t=>t.n===4&&!t.w.includes('3'))]){
 const orbits=triangleRoleOrbits(template,rootSymmetries(template));
 classes.push({root:template.id,classes:orbits});
 for(const c of orbits)cases.push(triangleSpokes(template,c.trip,c.sign,banks));
}
if(cases.length!==575||cases.some(c=>c.accepted[5]))throw Error('incomplete exhaustion');
fs.mkdirSync(out,{recursive:true});
for(const [name,data] of Object.entries({'triangle-and-three-matching-edges.json':cases,'triangle-root-orbits.json':classes})){
 const raw=JSON.stringify(data)+'\n';fs.writeFileSync(out+'/'+name,raw);console.log(sha(raw),name);
}
