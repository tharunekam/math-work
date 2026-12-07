/** Enumerate labelled exterior sites of a maximum ordinary core on nine points. */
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

function ordinaryCores(templates,bank,options={}){
 const data=[];const sum=[0,0,1,3,6,10,15,21,28,36];
 for(const t of templates){
  const k=t.n,g=new Int8Array(81).fill(-1),base=[0,0,0];const sums=k=>Array.from({length:k},(_,i)=>i);
  function set(i,j,c){g[9*i+j]=g[9*j+i]=c;}
  let z=0;for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){let c=+t.w[z++];base[c]++;set(i,j,c);}
  const chart={};for(let n=k+1;n<=9;n++){
   const restricted=[],cliques=[];
   for(let mask=0;mask<1<<n;mask++){if(!(mask>>(n-1)&1))continue;const v=sums(n).filter(i=>mask>>i&1);
    if(!bank[v.length]&&v.length!==k+1)continue;
    const edges=[];for(let a=0;a<v.length;a++)for(let b=a+1;b<v.length;b++)edges.push(9*v[a]+v[b]);
    if(bank[v.length])restricted.push([bank[v.length],edges]);if(v.length===k+1)cliques.push(edges);
   }
   chart[n]={restricted,cliques};
  }
  function geoms(n){
   const {cliques,restricted}=chart[n];
   if(cliques.some(es=>es.every(e=>g[e]<3)))return false;
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let a=0,b=0;
     for(let x=0;x<n;x++)if(x!==i&&x!==j){let bit=1<<(5*g[9*i+x]+g[9*j+x]);if(b&bit)return false;b|=a&bit;a|=bit;}}
   for(const [allowed,es] of restricted){let co=0x7fff,next=0,w=0;for(const e of es){const c=g[e];let p=co>>>(3*c)&7;if(p===7){p=next++;if(next===5)break;co=co&~(7<<(3*c))|p<<(3*c);}w=4*w+p;}
    if(next<=4&&!allowed.has(w))return false;}
   return true;
  }
  const enough=(h,marks,n)=>marks+9-n<=6&&h.reduce((a,v)=>a+Math.max(0,10-v),0)<=36-sum[n]-(9-n);
  const rows=[];
  for(let code=0;code<5**k;code++){let v=code,h=[0,0,0],m=0,w=[];for(let e=0;e<k;e++){let c=v%5;v=Math.floor(v/5);w.push(c);if(c>=3)m++;else h[c]++;set(e,k,c);}
   const total=h.map((v,j)=>v+base[j]);if(!m||!enough(total,m,k+1)||!geoms(k+1))continue;
   rows.push({code,w,h,m});}
  function spokes(site,row){for(let e=0;e<k;e++)set(e,site,row.w[e]);}
  const compat=rows.map(()=>new Map);let pairs=0,paints=0;
  for(let i=0;i<rows.length;i++){const a=rows[i];spokes(k,a);
   for(let j=i;j<rows.length;j++){const b=rows[j],flags=a.m+b.m;if(flags+7-k>6)continue;
    const h=base.map((v,e)=>v+a.h[e]+b.h[e]);if(h.reduce((s,v)=>s+Math.max(0,10-v),0)>36-sum[k+2]-(7-k)+1)continue;
    spokes(k+1,b);let colours=0;
    for(let c=0;c<5;c++){if(c<3)h[c]++;set(k,k+1,c);if(enough(h,flags+Number(c>=3),k+2)&&geoms(k+2)){colours|=1<<c;paints++;}if(c<3)h[c]--;}
    if(colours){compat[i].set(j,colours);pairs++;}
   }
  }
  const typ=Array(10).fill(0),examined=Array(10).fill(0),examples=[];typ[k+1]=rows.length;typ[k+2]=paints;
  function grow(fixed,h,marks){
    const n=k+fixed.length;if(n===9){if(examples.length<5)examples.push({fixed:[...fixed].map(i=>rows[i].code),colours:Array.from(g)});return;}
    const last=fixed[fixed.length-1];
    for(const [j] of compat[last]){
      const masks=fixed.map(i=>compat[i].get(j)??0);if(masks.some(v=>!v))continue;
      const b=rows[j],total=h.map((v,e)=>v+b.h[e]);const flags=marks+b.m;
      if(flags+8-n>6)continue;spokes(n,b);
      function paint(p,rich){if(p===fixed.length){examined[n+1]++;if(!enough(total,rich,n+1)||!geoms(n+1))return;typ[n+1]++;grow([...fixed,j],total,rich);return;}
       for(let c=0;c<5;c++)if(masks[p]>>c&1){set(k+p,n,c);if(c<3)total[c]++;paint(p+1,rich+Number(c>=3));if(c<3)total[c]--;}
      }
      paint(0,flags);
    }
  }
  if(!options.pairsOnly)for(let i=0;i<rows.length;i++){const a=rows[i];spokes(k,a);
    for(const [j,mask] of compat[i]){const b=rows[j];spokes(k+1,b);const h=base.map((v,e)=>v+a.h[e]+b.h[e]);for(let c=0;c<5;c++)if(mask>>c&1){set(k,k+1,c);if(c<3)h[c]++;grow([i,j],h,a.m+b.m+Number(c>=3));if(c<3)h[c]--;}}
  }
  data.push({root:t.id,order:k,base,rows:rows.length,pairs,paints,accepted:typ.slice(k+1),examined:examined.slice(k+3),examples});
 }
 return data;
}

const [file,out,orderArg,firstArg,lastArg]=process.argv.slice(2);
const raw=fs.readFileSync(file);
if(crypto.createHash('sha256').update(raw).digest('hex')!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('catalogue mismatch');
const rs=raw.toString().trim().split(/\r?\n/).map(l=>{const [id,flag,n,w]=l.split(' ');return {id:+id,flag,n:+n,w};}).filter(r=>r.flag==='K');
const order=Number(orderArg);
if(![4,5,6,7].includes(order))throw Error('expected a four-, five-, six-, or seven-site core');
const list=rs.filter(r=>r.n===order&&!r.w.includes('3')&&(!firstArg||r.id>=+firstArg)&&(!lastArg||r.id<=+lastArg));
if(!list.length)throw Error('no core selected');
const result=ordinaryCores(list,smallBanks(rs));
fs.writeFileSync(out,JSON.stringify(result)+'\n');
if(result.some(r=>r.examples.length>0))process.exitCode=1;
