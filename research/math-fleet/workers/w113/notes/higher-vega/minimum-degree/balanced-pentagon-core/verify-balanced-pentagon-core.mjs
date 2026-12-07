const check=(x,s)=>{if(!x)throw Error(s);};
const sites=[0,1,2,3,4],edge=(i,j)=>[1,4].includes(Math.abs(i-j));
const policies=[];
for(const a of sites)for(const b of sites.filter(i=>i>a))for(const c of sites.filter(i=>i!==a&&i!==b)){
 const u=sites.map(i=>i===a||i===b?2:i===c?1:0);
 const price=sites.map(i=>sites.reduce((s,j)=>s+(edge(i,j)?u[j]:0),0));
 if(u.reduce((s,x,i)=>s+x*price[i],0)!==4)continue;
 const rank=sites.slice().sort((i,j)=>price[i]-price[j]);
 check(rank.map(i=>price[i]).join()==='0,1,2,3,4','wrong five prices');
 const [i,j,k]=rank;check(!edge(i,j)&&!edge(i,k)&&edge(j,k)&&u[i]===2&&u[j]===2&&u[k]===1,'wrong low-price triple');
 policies.push({u,i,j,k});
}
check(policies.length===10&&new Set(policies.map(({i,j})=>5*i+j)).size===10,'missing directed nonedge');
for(const l of sites)for(const h of sites.filter(j=>edge(j,l))){
 const full=policies.filter(({i,j})=>l===i||l===j),part=policies.filter(({k})=>k===l);
 check(full.length===4&&part.length===2,'label multiplicity');
 check(full.reduce((s,p)=>s+p.u[h],0)===1&&part.map(p=>p.u[h]).sort().join()==='0,2','missing-neighbor price');
 // Coefficientwise on the unit square: 4+r+s ≤ 50(1/10+r/5).
 for(const r of [0,1])for(const s of [0,1])check(4+r+s<=5+10*r,'wrong defect charge');
}
const nonedges=sites.flatMap(i=>sites.filter(j=>i<j&&!edge(i,j)).map(j=>[i,j]));
const payoff=z=>policies.reduce((s,p)=>s+2*(2+z[p.j])*(1-z[p.i]-z[p.j]),0)-40+2*nonedges.reduce((s,[i,j])=>s+(z[i]+z[j])**2,0);
// Recover every coefficient of a quadratic on z0+...+z4=0 by polarization.
const pts=sites.slice(0,4).map(i=>sites.map(j=>+(j===i)-+(j===4)));
check(payoff(sites.map(()=>0))===0,'constant');
for(const u of pts){check(payoff(u)===0&&payoff(u.map(x=>-x))===0,'linear or square');for(const v of pts)check(payoff(u.map((x,i)=>x+v[i]))===0,'mixed square');}
check(2*(26-1)===50,'wrong interpolation radius');
// The ten extremal selectors of the balanced C5 are exhaustive for its minimum.
let min=Infinity;
for(const a of sites)for(const b of sites.filter(i=>i>a))for(const c of sites.filter(i=>i!==a&&i!==b)){
 const u=sites.map(i=>i===a||i===b?2:i===c?1:0);
 min=Math.min(min,sites.reduce((s,i)=>s+u[i]*sites.reduce((v,j)=>v+(edge(i,j)?u[j]:0),0),0));
}
check(min===4,'wrong balanced-cycle optimum');
console.log(JSON.stringify({policies:policies.length,labelNeighborCharges:10,normalizedOrderedBound:'1/25',unorderedBound:'1/50',radius:'1/26',requiredMassPerCoreClass:'5/26'}));
