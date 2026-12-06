/** Produce explicit projected witnesses and original progressions for finite proof trees. */
export function suggestionChart(rows) {
 const size=2**22, pool=new Uint16Array(size);
 for(let i=0;i<rows.length;i++) if(!pool[rows[i]])pool[rows[i]]=i+1;
 for(let bit=1;bit<size;bit*=2) for(let base=0;base<size;base+=bit*2)
   for(let i=base;i<base+bit;i++){const v=pool[i+bit];if(v && (!pool[i]||pool[i]>v))pool[i]=v;}
 const entries=rows.length+1,dag=[];
 let ids=Uint32Array.from(pool);
 const counts=[];
 for(let bit=0;bit<22;bit++){
   const map=new Map(),next=new Uint32Array(ids.length/2);
   const stride=entries+dag.length+1;
   for(let i=0;i<next.length;i++){
     const a=ids[2*i],b=ids[2*i+1];
     if(a===b){next[i]=a;continue;}
     const key=a*stride+b;
     let k=map.get(key);
     if(k===undefined){k=entries+dag.length;dag.push([bit,a,b]);map.set(key,k);}
     next[i]=k;
   }
   ids=next;counts.push(map.size);
 }
 const root=ids[0];
 for(let w=0;w<size;w++){
   let index=root;
   while(index>=entries){const [bit,lo,hi]=dag[index-entries];index=w&(1<<bit)?hi:lo;}
   if(index!==pool[w]||(index && ((w&rows[index-1])!==w)))throw Error('unjustified projected upper');
 }
 return {root,counts,pool,dag};
}

export function physicalCertificates(pop,flags,hints,representatives,physical,ban,count=8){
 const answer=[],sources=new Set();
 const lines=[];
 for(let d=1;3*d<67;d++)for(let a=0;a+3*d<67;a++){
   const points=[a,a+d,a+2*d,a+3*d], right=points.filter(p=>p>=45).map(p=>p-45);
   if(right.length<2)continue;
   let lo=0,hi=0;for(const p of points.filter(p=>p<45)){if(p<32)lo|=1<<p;else hi|=1<<(p-32);}
   const mask=right.reduce((s,p)=>s+(1<<p),0);
   lines.push({a,d,right,mask,lo,hi});
 }
 lines.sort((a,b)=>a.right.length-b.right.length||a.d-b.d||a.a-b.a);
 physical(pop,w=>{
   if(answer.length===count)return;
   const start=4194303^ban(w);
   if(flags[start]||sources.has(start))return;
   const low=w|0,high=Math.floor(w/2**32);
   const rows=lines.filter(e=>(low&e.lo)===e.lo&&(high&e.hi)===e.hi&&(start&e.mask)===e.mask);
   for(let bits=start;bits;bits&=bits-1){
     const pivot=bits&-bits;
     if(!flags[start^pivot])continue;
     let blocked=0;for(const e of rows)if(e.right.length===2&&(e.mask&pivot))blocked|=e.mask^pivot;
     if(flags[start&~blocked])return;
   }
   const nodes=[],memo=new Map();
   function visit(a){
     if(memo.has(a))return memo.get(a);
     let node=null;
     if(flags[a]){
       const ix=hints[a]-1;
       if(ix<0||(a&representatives[ix][0])!==a)throw Error('unsound leaf index');
       node={available:a,row:ix};
     }else{
       const e=rows.find(r=>(a&r.mask)===r.mask);
       if(!e)return -1;
       const children=[];
       for(const site of e.right){
         const child=visit(a^(1<<site));
         if(child<0)return -1;
         children.push(child);
       }
       node={available:a,start:e.a,step:e.d,children};
     }
     const ix=nodes.length;nodes.push(node);memo.set(a,ix);
     return ix;
   }
   const root=visit(start);
   if(root<0||nodes.length<5)return;
   sources.add(start);answer.push({left:w,available:start,root,nodes});
 });
 if(answer.length!==count)throw Error('incomplete fixture set');
 return answer;
}
