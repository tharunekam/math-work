'use strict';
const assert=require('node:assert/strict');
const {models}=require('./pasch-cone-fillings.cjs');
const plans=require('./three-cap-seven-certificates.json');
const shapes=[[0,0,5,0],[0,1,3,1],[0,2,1,2],[1,0,2,2],[1,1,0,3]];
const choose2=x=>x*(x-1)/2;
function moment(q){return [1,...q,...q.flatMap((a,i)=>q.slice(i).map((b,k)=>k?a*b:choose2(a)))];}
function coloredRows(m,p,out) {
 const rays=m.lines.filter(l=>l.includes(p)).map(l=>l.filter(x=>x!==p));
 const color=Array(13).fill(4), options=[[0,0],[0,3],[3,0],[3,3],[1,2],[2,1]];
 const kind=[0,1,1,2,3,3],counts=[0,0,0,0];
 function assign(i){
  if(i===6){const marks=[0,0,0];for(const [x,y,z] of m.lines)if(color[x]<3&&color[x]===color[y]&&color[y]===color[z])marks[color[x]]++;
   const r=[...counts,marks[0],marks[1]+marks[2]];out.set(r.join(','),r);return;}
  for(let j=0;j<options.length;j++){const [x,y]=rays[i];[color[x],color[y]]=options[j];counts[kind[j]]++;assign(i+1);counts[kind[j]]--;}
 }
 assign(0);
}
function possible(g) {
 let states=new Map([['0,0,0,0',[0,0,0,0]]]);
 for(let k=0;k<5;k++)for(let h=0;h<g[k];h++){
  const next=new Map(states);for(const a of states.values())if(a.reduce((s,x)=>s+x)<6)
   for(let j=0;j<4;j++)if(shapes[k][j]){const v=a.slice();v[j]++;next.set(v.join(','),v);}
  states=next;}
 return new Set([...states].filter(([k,r])=>r.reduce((a,b)=>a+b)===6).map(e=>e[0]));
}
function target(g){const n=[0,0,0,0];
 for(let k=0;k<5;k++)shapes[k].forEach((z,i)=>n[i]+=z*g[k]);
 const pairs=[];for(let i=0;i<4;i++)for(let j=i;j<4;j++)pairs.push((i===j?choose2(n[i]):n[i]*n[j])-
   g.reduce((s,v,k)=>s+v*(i===j?choose2(shapes[k][i]):shapes[k][i]*shapes[k][j]),0));
 return [130,...n.map(v=>12*v),...pairs];}
function twoCenters(m){const out=[];for(const e of m.lines){const ps=m.pasches.filter(P=>P.includes(e));if(ps.length!==2)continue;
 let count=0;for(const a of e){const xs=ps.flatMap(P=>[...new Set(P.flat())].filter(x=>!e.includes(x)&&!P.some(l=>l.includes(x)&&l.includes(a))));
  if(m.lines.some(l=>l.includes(a)&&xs.every(x=>l.includes(x))))count++;}
 assert.ok(count<=1);out.push(count);}return out;}
const rows=new Map;for(const m of models)for(let p=0;p<13;p++)coloredRows(m,p,rows);
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0),summaries=[];
for(const {d,k,alpha,beta,den,rows:co} of plans){
 const [n0,n1,n2,n3]=k;assert.equal(k.reduce((s,x)=>s+x),13);assert.equal(k.reduce((s,x,i)=>s+i*x,0),d);
 const scores=[];for(let t=0;t<=n2;t++){const g=[n0,n1,n2-t,t,n3],h=co[t]||co[0],ok=possible(g);
  for(const r of rows.values())if(ok.has(r.slice(0,4).join(',')))assert.ok(dot(h,moment(r.slice(0,4)))<=den*(alpha*r[4]+beta*r[5]));
  scores.push(dot(h,target(g)));}
 let num=Infinity;for(let i=0;i<=n2;i++)for(let j=0;i+j<=n2;j++)for(let h=0;i+j+h<=n2;h++)num=Math.min(num,scores[i]+scores[j]+scores[h]);
 const div=den*(alpha+2*beta),gcd=(a,b)=>b?gcd(b,a%b):a,g=gcd(num,div);
 summaries.push({d,localCounts:k,lower:[num/g,div/g],distinct:Math.ceil(num/div)});
}
for(let i=0;i<=13;i++)for(let j=0;i+j<=13;j++)for(let h=0;i+j+h<=13;h++){const k=13-i-j-h,d=j+2*h+3*k;
 if(d>=36)assert.ok(summaries.some(p=>p.localCounts.join(',')===[i,j,h,k].join(',')));}
const bounds=[36,37,38,39].map(d=>Math.min(...summaries.filter(p=>p.d===d).map(p=>p.distinct)));
assert.deepEqual(bounds,[2,12,24,39]);console.log(JSON.stringify({colorRows:rows.size,twoPaschDoubleCenters:models.map(twoCenters),summaries,bounds},null,2));
