'use strict';
// Grade a complete regular nonagon and its calibrated observer bank at a single good residue place.
function orbitGrade(cell){
 const {F,pins,labels,nonpins,dist}=cell,p=F.p;
 const sum=points=>points.reduce((s,v)=>[F.add(s[0],v[0]),F.add(s[1],v[1])],[0,0]);
 const O=sum(pins).map(x=>F.scale(x,F.inv(9))),R=dist(O,pins[0]);
 if(!R||R>=p||pins.some(v=>dist(v,O)!==R)||labels.includes(R))throw Error('invalid regular rim or radius');
 const ring=pins.map(v=>[F.sub(v[0],O[0]),F.sub(v[1],O[1])]);
 const dot2=(x,y)=>F.sub(F.add(dist(x,[0,0]),dist(y,[0,0])),dist(x,y));
 const cos=[...new Set(ring.map(v=>F.div(dot2(v,ring[0]),R)))];
 if(cos.length!==5)throw Error('incorrect cosine list');
 const old=new Set(labels), allL=new Set(nonpins.flatMap(y=>pins.map(P=>dist(y.x,P))));
 const bank=nonpins.map(b=>({u:[F.sub(b.x[0],O[0]),F.sub(b.x[1],O[1])],fresh:b.fresh,x:b.x,
                            ds:pins.map(P=>dist(P,b.x))}));
 const bankCross=bank.map(a=>bank.map(b=>dist(a.x,b.x))),half=F.inv(2);
 function sqrtQ(x){
   const a=x%p,b=Math.floor(x/p);if(!b)return F.sqrt(a);
   const norm=F.minus(F.times(a,a),F.times(F.nr,F.times(b,b))),w=F.sqrt(norm);
   if(w>=p)return null;
   for(const t of [w,F.minus(0,w)]){
     const c=F.sqrt(F.times(F.plus(a,t),half));if(!c||c>=p)continue;
     const d=F.div(b,F.plus(c,c)),y=c+p*d;if(F.mul(y,y)!==x)throw Error('incorrect Fq square root');return y;
   }
   throw Error('failed Fq square root');
 }
 const parameters=new Map();
 for(const L of allL)for(const C of cos){
   const constant=F.sub(1,F.scale(L,F.inv(R)));
   const disc=F.sub(F.times(C,C),F.scale(constant,4)),s=sqrtQ(disc);
   if(s!==null){
     for(const t of [s,F.sub(0,s)]){
       const r=F.scale(F.add(C,t),half);
       parameters.set('base:'+r,{r:[r,0],D:0});
     }
   }else parameters.set('quadratic:'+C+','+constant,{r:[F.times(C,half),half],D:disc});
 }
 const stat={distinctL:allL.size,parameterOrbits:parameters.size,quadratic:0,maxCardinalityUpperBound:0,selections19:0,minRare19:null,large:{},exceptional:[]};
 const encode=(x,y)=>x+':'+y;
 for(const {r,D} of parameters.values()){
   if(D)stat.quadratic++;
   const square=[F.add(F.mul(r[0],r[0]),F.mul(D,F.mul(r[1],r[1]))),F.scale(F.mul(r[0],r[1]),2)];
   function quadratic(a,b,c){return [F.add(c,F.add(F.mul(a,square[0]),F.mul(b,r[0]))),F.add(F.mul(a,square[1]),F.mul(b,r[1]))];}
   const ids=new Map(), fixed=new Set(old);
   for(const h of old)ids.set(encode(h,0),ids.size);
   for(const C of cos){const [x,y]=quadratic(R,F.minus(0,F.times(R,C)),R),s=encode(x,y);if(!ids.has(s))ids.set(s,ids.size);if(!y)fixed.add(x);}
   const val=(a,b,c)=>{const u=quadratic(a,b,c);return ids.get(encode(u[0],u[1]))??-1;};
   const fixedId=d=>ids.get(encode(d,0))??-1;
   const candidates=[];
   for(let j=0;j<9;j++)candidates.push({kind:'orbit',j,ds:ring.map(v=>val(R,F.sub(0,dot2(ring[j],v)),R))});
   if(candidates.some(a=>a.ds.includes(-1)))throw Error('rim cosines are not closed under rotation');
   for(let j=0;j<bank.length;j++)if(bank[j].fresh.every(x=>fixed.has(x)))
     candidates.push({kind:'bank',j,ds:bank[j].ds.map(fixedId)});
   function color(a,b){
     if(a.kind==='orbit'&&b.kind==='orbit')return val(dist(pins[a.j],pins[b.j]),0,0);
     if(a.kind==='bank'&&b.kind==='bank')return fixedId(bankCross[a.j][b.j]);
     if(a.kind==='bank')[a,b]=[b,a];
     return val(R,F.sub(0,dot2(ring[a.j],bank[b.j].u)),dist(O,bank[b.j].x));
   }
   const m=new Int16Array(ids.size);
   for(let i=0;i<9;i++)for(let j=0;j<i;j++)m[fixedId(dist(pins[i],pins[j]))]++;
   const compatible=candidates.filter((v,i)=>i===0||color(v,candidates[0])>=0);
   const matrix=compatible.map((a,i)=>compatible.slice(0,i).map(b=>color(a,b)));
   const selected=[0];for(const id of compatible[0].ds)m[id]++;
   let deepest=10,bad=0;
   function visit(start){
     const n=9+selected.length;deepest=Math.max(deepest,n);
     if(n>=19){
       let rare=0;for(const c of m)if(c>0&&c<=n)rare++;
       const tally=stat.large[n]??={count:0,minRare:100};tally.count++;tally.minRare=Math.min(tally.minRare,rare);
       if(n===19){
         stat.selections19++;
         stat.minRare19=stat.minRare19===null?rare:Math.min(stat.minRare19,rare);
       }
       if(rare<2)bad++;
     }
     for(let j=start;j<compatible.length;j++){
       if(!selected.every(i=>matrix[j][i]>=0))continue;
       for(const c of compatible[j].ds)m[c]++;
       for(const i of selected)m[matrix[j][i]]++;
       selected.push(j);visit(j+1);selected.pop();
       for(const i of selected)m[matrix[j][i]]--;
       for(const c of compatible[j].ds)m[c]--;
     }
   }
   visit(1);stat.maxCardinalityUpperBound=Math.max(stat.maxCardinalityUpperBound,deepest);
   if(bad)stat.exceptional.push({r,D,bad});
 }
 return stat;
}
module.exports={orbitGrade};
