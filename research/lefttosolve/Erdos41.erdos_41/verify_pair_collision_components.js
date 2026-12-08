// Exact deterministic regression for PairCollisionComponentClassification.md
function verify(){
 let stats={rows:0,plus:0,tripleWords:0,pairSupports:0,components:0,sumComponents:0,diffComponents:0,multiComponents:0,midpoints:0,isolatedAP:0,colourChecks:0,prefixes:0,sharpDonors:0};
 let seed=271828;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const ok=(b,msg)=>{if(!b)throw Error(msg)};
 function test(A,sharp=false){
 A=[...new Set(A)].sort((a,b)=>a-b);const n=A.length;stats.rows++;let sums=new Map();
 for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){stats.tripleWords++;const s=A[i]+A[j]+A[k],mask=(1<<i)|(1<<j)|(1<<k);let old=sums.get(s)||[];if(old.some(v=>!(v&mask)))return false;old.push(mask);sums.set(s,old);}
 stats.plus++;const ps=new Map(),edges=[];
 for(let i=0;i<n;i++)for(let j=i;j<n;j++){let s=A[i]+A[j],p=[i,j],old=ps.get(s)||[];for(let q of old){let e=[...new Set([...p,...q])].sort((a,b)=>a-b);edges.push({e,p,q});}old.push(p);ps.set(s,old);}
 stats.pairSupports+=edges.length;
 const E4=edges.filter(x=>x.e.length===4),E3=edges.filter(x=>x.e.length===3);
 const match=[],comps=[],occupied=new Set(),equal=(a,b)=>a.length===b.length&&a.every(x=>b.includes(x)),inter=(a,b)=>a.filter(x=>b.includes(x));
 let rem=E4.slice();
 while(rem.length){
 let E=rem.shift(),ce=[E],u=new Set(E.e);
 for(let changed=true;changed;){changed=false;for(let i=rem.length-1;i>=0;i--)if(rem[i].e.some(x=>u.has(x))){let F=rem.splice(i,1)[0];ce.push(F);F.e.forEach(x=>u.add(x));changed=true;}}
 let pairs,kind;
 if(ce.length===1){pairs=[E.p,E.q];kind="sum";}
 else{
 const F=ce.find(x=>x!==E&&inter(x.e,E.e).length);let P=inter(E.e,F.e);ok(P.length===2,"intersection size");
 pairs=[P,E.e.filter(x=>!P.includes(x)),F.e.filter(x=>!P.includes(x))];
 kind=equal(P,E.p)||equal(P,E.q)?"sum":"diff";
 for(let changed=true;changed;){changed=false;let known=new Set(pairs.flat());for(let G of ce){const hit=G.e.filter(x=>known.has(x));if(!hit.length)continue;ok(hit.length===2||hit.length===4,"odd intersection");let full=pairs.filter(p=>p.every(x=>G.e.includes(x)));ok(full.length===hit.length/2,"split pair");if(hit.length===2){pairs.push(G.e.filter(x=>!known.has(x)));changed=true;break;}}}
 }
 ok(pairs.flat().length===u.size&&pairs.flat().every(x=>u.has(x)),"cover");
 const val=p=>kind==="sum"?A[p[0]]+A[p[1]]:Math.abs(A[p[0]]-A[p[1]]);
 ok(pairs.every(p=>val(p)===val(pairs[0])),"pair value");
 ok(ce.length===pairs.length*(pairs.length-1)/2,"complete");
 for(let G of ce)ok(pairs.filter(p=>p.every(x=>G.e.includes(x))).length===2,"all edges unions");
 comps.push({pairs,kind,u,mid:null,ap:0});pairs.forEach(p=>match.push(p));u.forEach(x=>occupied.add(x));
 stats.components++;stats[kind==="sum"?"sumComponents":"diffComponents"]++;if(pairs.length>=3)stats.multiComponents++;
 }
 let residual=[];
 for(let G of E3){
 let cs=comps.filter(c=>G.e.some(x=>c.u.has(x)));
 if(!cs.length){ok(!residual.some(H=>inter(H.e,G.e).length),"intersect residual AP");residual.push(G);const ends=G.p[0]===G.p[1]?G.q:G.p;match.push(ends);stats.isolatedAP++;continue;}
 ok(cs.length===1,"cross-component AP");let c=cs[0],mid=G.p[0]===G.p[1]?G.p[0]:G.q[0],ends=G.p[0]===G.p[1]?G.q:G.p;
 ok(c.kind==="sum"&&c.pairs.some(p=>equal(p,ends))&&!occupied.has(mid),"AP attached incorrectly");ok(c.mid===null||c.mid===mid,"two midpoints");c.mid=mid;c.ap++;
 }
 for(let c of comps)if(c.mid!==null){ok(c.ap===c.pairs.length,"missing AP");stats.midpoints++;}
 ok(new Set(match.flat()).size===2*match.length,"overlapping matching");
 for(let G of edges)ok(match.some(p=>p.every(x=>G.e.includes(x))),"uncovered edge");
 for(let iter=0;iter<4;iter++){
 let order=Array.from({length:n},(_,i)=>i);if(iter)for(let i=n-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]];}
 let rank=Array(n);order.forEach((x,i)=>rank[x]=i);let color=Array(n).fill(0);for(let p of match)color[rank[p[0]]<rank[p[1]]?p[1]:p[0]]=1;
 let count=0;for(let i=0;i<n;i++){if(color[order[i]]===0)count++;ok(2*count>=i+1,"prefix");stats.prefixes++;}
 for(let z=0;z<2;z++){let B=A.filter((_,i)=>color[i]===z),ss=new Set();for(let i=0;i<B.length;i++)for(let j=i;j<B.length;j++)for(let k=j;k<B.length;k++){let t=B[i]+B[j]+B[k];ok(!ss.has(t),"not B3");ss.add(t);stats.colourChecks++;}}
 }
 if(sharp){ok(comps.length===1&&comps[0].pairs.length===n/2,"sharp structure");stats.sharpDonors++;}
 return true;
 }
 for(let m=0;m<32768;m++)test(Array.from({length:15},(_,i)=>i).filter(i=>m&(1<<i)));
 for(let z=0;z<3000;z++)test(Array.from({length:3+rnd(12)},()=>rnd(180)));
 for(let k=3;k<=10;k++){
 let D=Array.from({length:k},(_,i)=>4**i);
 ok(test(D.flatMap(x=>[10*x,10*x+1]),true),"doubled donor not plus");
 let C=Array.from({length:k},(_,i)=>8**i),M=8**k;
 ok(test(C.flatMap(x=>[M-x,M+x])),"symmetric not plus");
 ok(test([M,...C.flatMap(x=>[M-x,M+x])]),"midpoint not plus");
 }
 return stats;
}
console.log(JSON.stringify(verify(), null, 2));
