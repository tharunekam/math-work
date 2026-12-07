import {readFileSync} from 'node:fs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const check=(ok,msg)=>{if(!ok)throw Error(msg);};
const J=read('verified-jin.json').data,records=read('hard-occupancy-duals.json');
const legal=Array.from({length:2048},(_,m)=>m).filter(m=>J.edges.every(([a,b])=>!((m>>a&1)&&(m>>b&1))));
const H=[417,834,676,360,720],score=m=>J.wt.reduce((s,x,i)=>s+x*(m>>i&1),0);
check(legal.length===103&&legal.filter(m=>score(m)===9).sort((a,b)=>a-b).join()===H.slice().sort((a,b)=>a-b).join(),'wrong marked graph');
const images=[];
for(const sign of [-1,1])for(let d=0;d<5;d++){
 const cyc=i=>(sign*i+d+5)%5,pi=J.R.map((_,i)=>i===10?10:i<5?cyc(i):5+cyc(i-5));
 const map=m=>pi.reduce((z,k,i)=>z+((m>>i&1)<<k),0);
 check(J.R.every((r,i)=>map(r)===J.R[pi[i]])&&H.every((r,i)=>map(r)===H[cyc(i)]),'wrong pentagon action');
 images.push(pat=>pat.reduce((s,i)=>s|1<<cyc(i),0));
}
const nonneg=x=>Number.isSafeInteger(x)&&x>=0,cases=new Set(),summary=[];
for(const r of records){
 const {pattern,hard,marks,guards,primal,maximum:q,total:t}=r;
 check(pattern.map(i=>H[i]).join()===hard.join()&&marks.length===11&&guards.length===hard.length,'incorrect occupancy');
 const orbit=new Set(images.map(im=>im(pattern)));
 for(const x of orbit){check(!cases.has(x),'duplicated occupancy orbit');cases.add(x);}
 const M=legal.filter(m=>!H.includes(m)||hard.includes(m));
 const column=m=>marks.map((_,i)=>m>>i&1).concat(hard.map(h=>+( (m&h)===0 )));
 const y=marks.concat(guards);check(y.every(nonneg)&&y.reduce((s,x)=>s+x,0)===t&&t>0,'invalid dual mass');
 const dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0),value=m=>dot(column(m),y);
 check(Math.max(...M.map(value))===q&&hard.every((h,i)=>q-value(h)===r.deficits[i]),'incorrect incidence bound or compulsory deficit');
 check(primal.every(([m,w])=>M.includes(m)&&nonneg(w)&&w>0)&&new Set(primal.map(([m])=>m)).size===primal.length,'invalid capacity witness');
 const mass=primal.reduce((a,[m,w])=>a+w,0),vals=y.map((_,i)=>primal.reduce((s,[m,w])=>s+w*column(m)[i],0));
 check(mass>0&&Math.min(...vals)*t===q*mass,'unmatched incidence extremum');
 summary.push({name:r.name,rate:[q,t],patterns:orbit.size,occupiedDeficit:r.deficits});
}
check(cases.size===32&&records.length===8,'uncovered occupancy');
console.log(JSON.stringify(summary));
