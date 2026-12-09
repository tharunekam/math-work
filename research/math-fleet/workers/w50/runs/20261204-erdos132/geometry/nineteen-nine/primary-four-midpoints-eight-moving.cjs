'use strict';
const {polynomial:{add,sub,sc,mul,sq,gcd,quotient,exclude,one}}=require('./primary-four-midpoints-seven-chords.cjs');
const key=p=>p.join(','), two=[2n], B=[1n,0n,1n], B2=sq(B);
const sumsq=(x,y)=>add(sq(x),sq(y)),rad=f=>f.length>1?quotient(f,gcd(f,f.slice(1).map((v,i)=>v*BigInt(i+1)))):f;
function union(f,relations){
 if(relations.some(r=>!r.length))return f;
 if(!f.length){let u=one;for(const r of relations){const d=rad(r);if(d.length>1)u=mul(u,quotient(d,gcd(u,d)));}return u;}
 let missed=f;for(const r of relations){const g=gcd(missed,r);if(g.length>1)missed=quotient(missed,g);if(missed.length<=1)break;}
 return quotient(f,missed);
}
function observer(model){
 const C=[1n,0n,-1n],S=[0n,2n],axes=[[B,[]],[[],B],[C,S],model==='reflected'?[C,sc(S,-1)]:[S,C]];
 const pins=axes.flatMap(([x,y])=>[[x,y],[sc(x,-1),sc(y,-1)]]),palette=[];
 for(let i=0;i<8;i++)for(let j=0;j<i;j++){const v=sumsq(sub(pins[i][0],pins[j][0]),sub(pins[i][1],pins[j][1]));if(!palette.some(w=>key(w)===key(v)))palette.push(v);}
 if(palette.length!==8)throw Error('wrong chart palette');
 const walls=[B,...palette,...palette.flatMap((x,i)=>palette.slice(i+1).map(y=>sub(x,y)))];
 const results=new Map();let seeds=0,generic=0,passedNorm=0;
 function clean(f,bad){if(f.length<=1)return f;f=rad(f);for(const b of bad){f=exclude(f,b);if(f.length<=1)break;}return f;}
 for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)for(let c=b+1;c<5;c++){
  const T=sc(sub(pins[b][0],pins[a][0]),2),U=sc(sub(pins[b][1],pins[a][1]),2),V=sc(sub(pins[c][0],pins[a][0]),2),W=sc(sub(pins[c][1],pins[a][1]),2);
  const D=sub(mul(T,W),mul(U,V)),D2=sq(D),fixed=walls.concat([D]),old=palette.map(v=>mul(v,D2));
  for(let l=0;l<8;l++)for(let m=0;m<8;m++)for(let h=0;h<8;h++){
   seeds++;const E=sub(palette[l],palette[m]),F=sub(palette[l],palette[h]),X=sub(mul(E,W),mul(U,F)),Y=sub(mul(T,F),mul(V,E));
   if(!X.length&&!Y.length)continue;
   const radius=sub(sumsq(X,Y),mul(B2,D2));if(!radius.length)continue;
   const bad=[...fixed,radius,gcd(X,Y)];
   const spoke=i=>sumsq(sub(X,mul(D,pins[i][0])),sub(Y,mul(D,pins[i][1])));
   let f=clean(sub(spoke(a),old[l]),bad);if(f.length===1)continue;passedNorm++;
   const other=pins.map((_,i)=>i).filter(i=>i!==a&&i!==b&&i!==c).map(spoke),matches=other.map(v=>old.map(o=>sub(v,o)));
   let oldLocus=matches.map(r=>union(f,r));
   for(let i=0;i<other.length&&f.length!==1;i++)for(let j=0;j<i&&f.length!==1;j++){
    if(!f.length){const eq=[...matches[i],...matches[j],sub(other[i],other[j])];if(eq.some(v=>!v.length))continue;
     f=clean(union([],eq),bad);oldLocus=matches.map(r=>union(f,r));
    }else f=union(f,[oldLocus[i],oldLocus[j],sub(other[i],other[j])]);
   }
   if(f.length===1)continue;if(!f.length)generic++;
   const row={p:key(f),x:key(X),y:key(Y),d:key(D),seed:[a,b,c,l,m,h]};
   results.set([row.p,row.x,row.y,row.d].join('|'),row);
  }
 }
 return {model,seeds,passedNorm,generic,records:[...results.values()]};
}
function splitSites(data){
 if(data.generic)throw Error('unclassified generic sites');
 const parse=s=>s?s.split(',').map(BigInt):[],rows=data.records.map(r=>({p:parse(r.p),x:parse(r.x),y:parse(r.y),d:parse(r.d),seed:r.seed}));
 const cells=[];for(const r of rows){let p=r.p;for(let i=0,n=cells.length;i<n;i++){const c=cells[i],g=gcd(p,c.p);
  if(g.length<2)continue;if(g.length===c.p.length)c.rows.push(r);
  else{cells.push({p:g,rows:[...c.rows,r]});c.p=quotient(c.p,g);}
  p=quotient(p,g);if(p.length<2)break;
 }if(p.length>1)cells.push({p,rows:[r]});}
 const final=[];
 function visit(p,raw){
  const sites=[];for(const r of raw){let known=false;for(const v of sites){
   const eq=gcd(gcd(p,sub(mul(r.x,v.d),mul(v.x,r.d))),sub(mul(r.y,v.d),mul(v.y,r.d)));
   if(eq.length===p.length){known=true;break;}if(eq.length>1){visit(eq,raw);visit(quotient(p,eq),raw);return;}
  }if(!known)sites.push(r);}
  final.push({f:key(p),seeds:sites.map(v=>v.seed)});
 }
 for(const c of cells)visit(c.p,c.rows);
 return {model:data.model,seeds:data.seeds,passedNorm:data.passedNorm,generic:data.generic,records:rows.length,fields:final};
}
function run(){return ['reflected','exchanged'].map(model=>splitSites(observer(model)));}
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+'\n');
module.exports={observer,splitSites,run};
