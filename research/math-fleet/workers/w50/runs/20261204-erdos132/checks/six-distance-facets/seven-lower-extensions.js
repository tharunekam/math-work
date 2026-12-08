'use strict';
function lowerGrade(B,exactRadicals,options={}){
 const cap=options.cap??15;const histogram={},baseTokens=[];
 const F=exactRadicals(B.conductor),{add,sub,mul,scalar,inverse,from,inc,dec,prod,sqrt,sign,isolate,initial}=F;
 const V=B.coordinates.map(p=>p.map(F.parse)),N=V.map(([x,y])=>add(mul(x,x),mul(y,y))),G=V.map(p=>p.map(from)),iv=G.map(p=>p.map(x=>isolate(x)));
 const diff=(a,b)=>a.map((x,i)=>sub(x,b[i])),sq=([x,y])=>add(mul(x,x),mul(y,y)),dot=(a,b)=>add(mul(a[0],b[0]),mul(a[1],b[1]));
 const dist=(a,b)=>{const x=dec(a[0],b[0]),y=dec(a[1],b[1]);return inc(prod(x,x),prod(y,y));};
 const ballDist=(a,b)=>{const sub=(x,y)=>[x[0]-y[1],x[1]-y[0]],x=sub(a[0],b[0]),y=sub(a[1],b[1]);return initial.plus(initial.times(x,x),initial.times(y,y));};
 const meet=(a,b)=>a[0]<=b[1]&&b[0]<=a[1],pool=[],old=[],base=[],ib=[];
 function register(p){const v=isolate(p);for(let n=0;n<pool.length;n++){const u=pool[n];if(meet(v,u.v)&&sign(dec(p,u.p))===0)return n;}pool.push({p,v});return pool.length-1;}
 let pos=0;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){const k=sq(diff(V[i],V[j])),id=register(from(k)),label=B.edgeColors[pos++];if(!sign(from(k))||old[label]&&old[label].key!==k.key)throw Error('bad old metric');old[label]=k;baseTokens.push(id);base[id]=(base[id]||0)+1;ib.push(pool[id].v);}
 if(pool.length!==B.oldHues||old.length!==B.oldHues)throw Error('bad old palette');const maxOld=old.reduce((a,b)=>sign(from(sub(a,b)))>0?a:b);
 // Overlapping intervals can include several physical lengths. Each interval component with f pairs requires at least ceil(f/15) distinct lengths.
 function quick(v){v.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);let count=0,end=null,cost=0;for(const [l,h]of v){if(end===null||l>end){cost+=Math.ceil(count/cap);count=0;end=h;}else if(end<h)end=h;count++;}return cost+Math.ceil(count/cap)<=6;}
 const Z=[];let attempts=0,intervalPass=0;
 function consider(p){attempts++;const b=p.map(x=>isolate(x));if(!quick(ib.concat(iv.map(q=>ballDist(b,q)))))return;intervalPass++;
   function coincides(q,y){return meet(b[0],y[0])&&meet(b[1],y[1])&&!sign(dec(p[0],q[0]))&&!sign(dec(p[1],q[1]));}
   if(G.some((q,i)=>coincides(q,iv[i]))||Z.some(z=>coincides(z.p,z.b)))return;
   const edges=G.map(q=>register(dist(p,q))),cn=base.slice();for(const h of edges)cn[h]=(cn[h]||0)+1;
   if(cn.filter(Boolean).length>6||cn.some(c=>c>cap))return;Z.push({p,b,edges});
 }
 function cut(q,d,h){const s=sign(from(h));if(s<0)return;if(!s){consider(q.map(from));return;}const r=sqrt(h),perp=[scalar(d[1],-1),d[0]].map(x=>prod(from(x),r));consider(q.map((a,j)=>inc(from(a),perp[j])));consider(q.map((a,j)=>dec(from(a),perp[j])));}
 for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){
   const d=diff(V[j],V[i]),L=sq(d),qi=inverse(L),n=sub(N[j],N[i]);
   for(let k=j+1;k<7;k++){const e=diff(V[k],V[i]),m=sub(N[k],N[i]),D=sub(mul(d[0],e[1]),mul(d[1],e[0]));if(D.key!==F.zero.key){const a=scalar(inverse(D),1,2);consider([mul(a,sub(mul(n,e[1]),mul(m,d[1]))),mul(a,sub(mul(d[0],m),mul(e[0],n)))].map(from));}}
   for(const r of old)for(const s of old){const t=scalar(mul(add(L,sub(r,s)),qi),1,2),q=V[i].map((v,j)=>add(v,mul(t,d[j])));cut(q,d,sub(mul(r,qi),mul(t,t)));}
   if(B.oldHues===3)for(let k=0;k<7;k++)if(k!==i&&k!==j){const t=scalar(mul(sub(n,scalar(dot(V[k],d),2)),qi),1,2),q=V[k].map((v,j)=>add(v,mul(t,d[j])));for(const r of old)cut(q,d,sub(mul(r,qi),mul(t,t)));}
 }
 const lengths=Z.map((z,i)=>Z.slice(0,i).map(u=>register(dist(z.p,u.p)))),levels=[1,0,0,0,0,0],survivors=[];
 function walk(chosen,start,counts){
   if(chosen.length===5){if(options.visit)options.visit(baseTokens,chosen.map(i=>Z[i].edges),chosen.map((i,k)=>chosen.slice(0,k).map(j=>lengths[i][j])));const profile=[...Array(6-counts.size).fill(0),...counts.values()].sort((a,b)=>a-b).join();histogram[profile]=(histogram[profile]||0)+1;const hs=[...counts.keys()];if(hs.length===6&&hs.some(h=>sign(dec(pool[h].p,from(maxOld)))>0))survivors.push(chosen.slice());return;}
   for(let i=start;i<=Z.length-(5-chosen.length);i++){const c=new Map(counts);let ok=true;for(const h of [...Z[i].edges,...chosen.map(j=>lengths[i][j])]){const a=1+(c.get(h)||0);c.set(h,a);if(a>cap||c.size>6){ok=false;break;}}if(ok){levels[chosen.length+1]++;walk([...chosen,i],i+1,c);}}
 }
 walk([],0,new Map(base.map((n,i)=>[i,n])));return {id:B.id,attempts,intervalPass,candidates:Z.length,levels,cappedTwelveWithNewDiameter:survivors.length,survivors,...(options.cap?{histogram}:{})};
}
module.exports=lowerGrade;
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),F=require('./seven-real-radical-field.js'),B=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-lower-cyclotomic-anchors.json'),'utf8'));
if(B.models.length!==44||B.models.filter(v=>v.oldHues===3).length!==2)throw Error('incomplete input models');
const result=B.models.map(v=>lowerGrade(v,F));if(result.some(v=>v.levels[5]))throw Error('capped model reached twelve sites');console.log(JSON.stringify(result,null,2));}
