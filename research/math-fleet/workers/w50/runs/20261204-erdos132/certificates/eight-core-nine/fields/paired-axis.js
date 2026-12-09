'use strict';
function gradeAxes(cell,nonagon){
 const {F,pins,labels,nonpins,dist,freeAxes}=cell,p=F.p,zero=[0,0];
 const plusV=(a,b)=>a.map((x,i)=>F.add(x,b[i])),minusV=(a,b)=>a.map((x,i)=>F.sub(x,b[i])),mulV=(a,s)=>a.map(x=>F.mul(x,s));
 const O=mulV(pins.reduce(plusV,zero),F.inv(pins.length)),v=pins.map(P=>minusV(P,O));
 const n=pins.length,budget=9-labels.length;
 const dot2=(u,w)=>F.sub(F.add(dist(u,zero),dist(w,zero)),dist(u,w));
 function coordinateAxis(line){const L=line.split(',').map(Number);return [F.sub(0,L[1]),L[0]];}
 const axes=freeAxes.map(L=>({u:coordinateAxis(L.line),line:L.line,pairs:L.edges.length}));
 if(axes.some(a=>2*a.pairs!==n)||budget!==n/2||2*axes.length+n>=19)throw Error('full-pair axis scope');
 for(const a of axes){a.A=dist(zero,a.u);if(!a.A||a.A>=p)throw Error('isotropic axis');}
 const bank=nonpins.map(b=>({x:b.x,u:minusV(b.x,O),fresh:b.fresh,ds:pins.map(z=>dist(z,b.x))}));
 const cross=bank.map(a=>bank.map(b=>dist(a.x,b.x))),allL=new Set(bank.flatMap(b=>b.ds)),old=new Set(labels);
 const stats={axes:axes.length,distinctL:allL.size,parameters:0,nontrivialQuadratic:0,maxSize:0,large:{}};
 for(const axis of axes){
   const A=axis.A,cs=new Map();
   for(const w of v){const b=F.sub(0,dot2(axis.u,w)),c=dist(w,zero);cs.set(b+','+c,[b,c]);}
   if(cs.size!==budget)throw Error('incorrect rim groups');
   const params=new Map(),half=F.inv(2);
   function sqrtQ(x){
     const a=x%p,b=Math.floor(x/p);if(!b)return F.sqrt(a);
     const norm=F.minus(F.times(a,a),F.times(F.nr,F.times(b,b))),w=F.sqrt(norm);
     if(w>=p)return null;
     for(const t of [w,F.minus(0,w)]){const c=F.sqrt(F.times(F.plus(a,t),half));if(!c||c>=p)continue;
       const y=c+p*F.div(b,F.plus(c,c));if(F.mul(y,y)!==x)throw Error('incorrect square root');return y;
     }throw Error('square root missing');
   }
   const units=[axis.u];const K=q=>q.join(',');
   for(const a of axes){let r=F.sqrt(F.div(A,a.A));for(const h of [r,F.sub(0,r)]){const u=mulV(a.u,h);if(!units.some(z=>K(u)===K(z)))units.push(u);}}
   for(const L of allL)for(const [b,c] of cs.values()){
     const B=F.div(b,A),G=F.scale(F.sub(c,L),F.inv(A)),disc=F.sub(F.times(B,B),F.scale(G,4)),s=sqrtQ(disc);
     if(s===null)params.set('q:'+B+','+G,{r:[F.times(F.minus(0,B),half),half],D:disc});
     else for(const t of [s,F.sub(0,s)]){const r=F.scale(F.sub(t,B),half);params.set('r:'+r,{r:[r,0],D:0});}
   }
   stats.parameters+=params.size;
   for(const {r,D} of params.values()){
     if(D)stats.nontrivialQuadratic++;
     const sq=[F.add(F.mul(r[0],r[0]),F.mul(D,F.mul(r[1],r[1]))),F.scale(F.mul(r[0],r[1]),2)];
     function quad(a,b,c){return [F.add(c,F.add(F.mul(a,sq[0]),F.mul(b,r[0]))),F.add(F.mul(a,sq[1]),F.mul(b,r[1]))];}
     const ids=new Map(),fix=new Set(old);
     for(const l of old)ids.set(l+',0',ids.size);
     for(const [b,c] of cs.values()){const z=quad(A,b,c),k=K(z);if(!ids.has(k))ids.set(k,ids.size);if(!z[1])fix.add(z[0]);}
     const val=(a,b,c)=>ids.get(K(quad(a,b,c)))??-1,fixed=d=>ids.get(d+',0')??-1;
     const pool=[];
     for(const u of units){const ds=v.map(w=>val(A,F.sub(0,dot2(u,w)),dist(w,zero)));
       if(!ds.includes(-1))pool.push({u,ds});}
     if(!pool.length||pool[0].u!==axis.u)throw Error('missing chosen axis point');
     for(let j=0;j<bank.length;j++)if(bank[j].fresh.every(d=>fix.has(d)))pool.push({u:bank[j].u,j,ds:bank[j].ds.map(fixed)});
     function edge(a,b){
       if(a.j==null&&b.j==null)return val(dist(a.u,b.u),0,0);
       if(a.j!=null&&b.j!=null)return fixed(cross[a.j][b.j]);
       if(a.j!=null)[a,b]=[b,a];return val(A,F.sub(0,dot2(a.u,b.u)),dist(b.u,zero));
     }
     const candidates=pool.filter((b,j)=>j===0||edge(pool[0],b)>=0);
     const M=candidates.map((b,j)=>candidates.slice(0,j).map(a=>edge(a,b)));
     const sel=[0],freq=new Int16Array(ids.size);
     for(let i=0;i<n;i++)for(let j=0;j<i;j++)freq[fixed(dist(pins[i],pins[j]))]++;
     for(const c of candidates[0].ds)freq[c]++;
     function visit(start){
       const k=n+sel.length;stats.maxSize=Math.max(stats.maxSize,k);
       if(k>=19){const row=stats.large[k]??={count:0,minRare:100};row.count++;let rare=0;for(const m of freq)if(m&&m<=k)rare++;row.minRare=Math.min(row.minRare,rare);}
       for(let j=start;j<candidates.length;j++){
         if(!sel.every(i=>M[j][i]>=0))continue;
         for(const e of candidates[j].ds)freq[e]++;for(const i of sel)freq[M[j][i]]++;
         sel.push(j);visit(j+1);sel.pop();
         for(const e of candidates[j].ds)freq[e]--;for(const i of sel)freq[M[j][i]]--;
       }
     }visit(1);
   }
 }
 return stats;
}
module.exports={gradeAxes};
